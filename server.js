const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const PORT = process.env.PORT || 3000;
const WORLD_SEED = 67067;

const blockChanges = new Map(); // "x,y,z" -> id
const clients = new Map();      // socket -> playerState

const boss = {
  maxHp: 200,
  hp: 200,
  alive: true,
  x: 0,
  y: 26,
  z: -24,
  angle: 0
};

// Простая отправка WebSocket-фрейма (текст)
function wsSend(socket, data) {
  if (socket.destroyed) return;
  const payload = Buffer.from(JSON.stringify(data));
  const len = payload.length;
  let header;

  if (len < 126) {
    header = Buffer.alloc(2);
    header[0] = 0x81;
    header[1] = len;
  } else if (len < 65536) {
    header = Buffer.alloc(4);
    header[0] = 0x81;
    header[1] = 126;
    header.writeUInt16BE(len, 2);
  } else {
    header = Buffer.alloc(10);
    header[0] = 0x81;
    header[1] = 127;
    header.writeBigUInt64BE(BigInt(len), 2);
  }
  socket.write(Buffer.concat([header, payload]));
}

function broadcast(data, exceptSocket = null) {
  for (const sock of clients.keys()) {
    if (sock !== exceptSocket) wsSend(sock, data);
  }
}

// Движение босса (10 раз в секунду)
setInterval(() => {
  if (!boss.alive || clients.size === 0) return;
  boss.angle += 0.04;
  boss.x = Math.cos(boss.angle) * 14;
  boss.z = -24 + Math.sin(boss.angle * 0.8) * 12;
  boss.y = 22 + Math.sin(boss.angle * 2) * 3;
  broadcast({ type: 'bossUpdate', boss });
}, 100);

// HTTP-сервер отдаёт Index.html
const server = http.createServer((req, res) => {
  const filePath = path.join(__dirname, 'Index.html');
  fs.readFile(filePath, (err, content) => {
    if (err) {
      res.writeHead(404);
      return res.end('Index.html not found');
    }
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
    res.end(content);
  });
});

// WebSocket-подключение (RFC 6455)
server.on('upgrade', (req, socket) => {
  const key = req.headers['sec-websocket-key'];
  if (!key) return socket.destroy();

  const accept = crypto
    .createHash('sha1')
    .update(key + '258EAFA5-E914-47DA-95CA-C5AB0DC85B11')
    .digest('base64');

  socket.write(
    'HTTP/1.1 101 Switching Protocols\r\n' +
    'Upgrade: websocket\r\n' +
    'Connection: Upgrade\r\n' +
    `Sec-WebSocket-Accept: ${accept}\r\n\r\n`
  );

  const id = crypto.randomBytes(4).toString('hex');
  const player = {
    id,
    name: `Steve_${id.slice(0, 4)}`,
    color: `hsl(${Math.floor(Math.random() * 360)}, 70%, 55%)`,
    x: 0,
    y: 20,
    z: 0,
    yaw: 0,
    pitch: 0
  };
  clients.set(socket, player);

  wsSend(socket, {
    type: 'init',
    id,
    seed: WORLD_SEED,
    players: Array.from(clients.values()),
    changes: Array.from(blockChanges.entries()),
    boss
  });
  broadcast({ type: 'playerJoined', player }, socket);

  let buf = Buffer.alloc(0);

  socket.on('data', (chunk) => {
    buf = Buffer.concat([buf, chunk]);
    while (buf.length >= 2) {
      const opcode = buf[0] & 0x0f;
      const masked = (buf[1] & 0x80) !== 0;
      let len = buf[1] & 0x7f;
      let offset = 2;

      if (len === 126) {
        if (buf.length < 4) return;
        len = buf.readUInt16BE(2);
        offset = 4;
      } else if (len === 127) {
        if (buf.length < 10) return;
        len = Number(buf.readBigUInt64BE(2));
        offset = 10;
      }

      const maskLen = masked ? 4 : 0;
      if (buf.length < offset + maskLen + len) return;

      const mask = masked ? buf.subarray(offset, offset + 4) : null;
      const payload = Buffer.from(buf.subarray(offset + maskLen, offset + maskLen + len));
      if (masked) {
        for (let i = 0; i < payload.length; i++) payload[i] ^= mask[i % 4];
      }
      buf = buf.subarray(offset + maskLen + len);

      if (opcode === 0x8) return socket.end(); // close
      if (opcode === 0x9) { // ping -> pong
        socket.write(Buffer.from([0x8a, 0x00]));
        continue;
      }
      if (opcode !== 0x1) continue;

      let msg;
      try { msg = JSON.parse(payload.toString('utf8')); } catch { continue; }
      handleMessage(socket, player, msg);
    }
  });

  const cleanup = () => {
    if (!clients.has(socket)) return;
    clients.delete(socket);
    broadcast({ type: 'playerLeft', id: player.id });
  };
  socket.on('close', cleanup);
  socket.on('error', cleanup);
});

function handleMessage(socket, player, msg) {
  switch (msg.type) {
    case 'setName': {
      const clean = String(msg.name || '').trim().slice(0, 16);
      if (clean) player.name = clean;
      break;
    }
    case 'move': {
      player.x = msg.x;
      player.y = msg.y;
      player.z = msg.z;
      player.yaw = msg.yaw;
      player.pitch = msg.pitch;
      broadcast({ type: 'playerMoved', player }, socket);
      break;
    }
    case 'setBlock': {
      const { x, y, z, id } = msg;
      if (y < 0 || y >= 64) return;
      blockChanges.set(`${x},${y},${z}`, id);
      broadcast({ type: 'blockChanged', x, y, z, id });
      break;
    }
    case 'hitBoss': {
      if (!boss.alive) return;
      const safeDmg = Math.max(1, Math.min(40, Number(msg.dmg) || 5));
      boss.hp = Math.max(0, boss.hp - safeDmg);
      broadcast({ type: 'bossUpdate', boss });
      if (boss.hp <= 0) {
        boss.alive = false;
        broadcast({ type: 'bossDefeated', killer: player.name });
      }
      break;
    }
    case 'respawnBoss': {
      if (boss.alive) return;
      boss.hp = boss.maxHp;
      boss.alive = true;
      broadcast({ type: 'bossUpdate', boss });
      break;
    }
    case 'chat': {
      const text = String(msg.text || '').trim().slice(0, 120);
      if (text) broadcast({ type: 'chat', name: player.name, text });
      break;
    }
  }
}

server.listen(PORT, () => {
  console.log(`Mine & Craft server running on http://localhost:${PORT}`);
});
