const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');

const INDEX_HTML = fs.readFileSync(path.join(__dirname, 'index.html'));

const PIECE_VALUES = { P: 1, N: 3, B: 3, R: 5, Q: 9, K: 100 };
const PIECE_NAMES = { P: 'Пешка', N: 'Конь', B: 'Слон', R: 'Ладья', Q: 'Ферзь', K: 'Король' };

const MODES = {
  '1v1': { label: '1 на 1 (Игрок vs НПС)', slotsPerTeam: 1, allHuman: false, auraAlways: false },
  '2v2': { label: '2 на 2 (2 Игрока vs 2 НПС)', slotsPerTeam: 2, allHuman: false, auraAlways: false },
  '3v3': { label: '3 на 3 (3 Игрока vs 3 НПС)', slotsPerTeam: 3, allHuman: false, auraAlways: false },
  'all': { label: 'Всё вместе (W/L Аура + Эдит)', slotsPerTeam: 3, allHuman: true, auraAlways: true }
};

const rooms = new Map();

function genCode() {
  const chars = 'ABCDEFGHJKLMNPQRSTUVWXYZ23456789';
  let code = '';
  do {
    code = '';
    for (let i = 0; i < 4; i++) code += chars[Math.floor(Math.random() * chars.length)];
  } while (rooms.has(code));
  return code;
}

function sanitizeName(name) {
  return String(name || '').trim().replace(/\s+/g, ' ').slice(0, 18) || 'Игрок';
}

function initialBoard() {
  const back = ['R', 'N', 'B', 'Q', 'K', 'B', 'N', 'R'];
  const b = Array.from({ length: 8 }, () => Array(8).fill(null));
  for (let c = 0; c < 8; c++) {
    b[0][c] = { color: 'b', type: back[c] };
    b[1][c] = { color: 'b', type: 'P' };
    b[6][c] = { color: 'w', type: 'P' };
    b[7][c] = { color: 'w', type: back[c] };
  }
  return b;
}

function cloneBoard(b) {
  return b.map((row) => row.map((p) => (p ? { ...p } : null)));
}

function inBounds(r, c) {
  return r >= 0 && r < 8 && c >= 0 && c < 8;
}

function findKing(board, color) {
  for (let r = 0; r < 8; r++) {
    for (let c = 0; c < 8; c++) {
      const p = board[r][c];
      if (p && p.color === color && p.type === 'K') return { r, c };
    }
  }
  return null;
}

function isSquareAttacked(board, tr, tc, byColor) {
  // Pawns
  const pr = byColor === 'w' ? tr + 1 : tr - 1;
  if (inBounds(pr, tc - 1)) {
    const p = board[pr][tc - 1];
    if (p && p.color === byColor && p.type === 'P') return true;
  }
  if (inBounds(pr, tc + 1)) {
    const p = board[pr][tc + 1];
    if (p && p.color === byColor && p.type === 'P') return true;
  }
  // Knights
  const kMoves = [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]];
  for (const [dr, dc] of kMoves) {
    const r = tr + dr, c = tc + dc;
    if (inBounds(r, c)) {
      const p = board[r][c];
      if (p && p.color === byColor && p.type === 'N') return true;
    }
  }
  // King
  for (let dr = -1; dr <= 1; dr++) {
    for (let dc = -1; dc <= 1; dc++) {
      if (!dr && !dc) continue;
      const r = tr + dr, c = tc + dc;
      if (inBounds(r, c)) {
        const p = board[r][c];
        if (p && p.color === byColor && p.type === 'K') return true;
      }
    }
  }
  // Sliders
  const diag = [[-1,-1],[-1,1],[1,-1],[1,1]];
  for (const [dr, dc] of diag) {
    let r = tr + dr, c = tc + dc;
    while (inBounds(r, c)) {
      const p = board[r][c];
      if (p) {
        if (p.color === byColor && (p.type === 'B' || p.type === 'Q')) return true;
        break;
      }
      r += dr; c += dc;
    }
  }
  const ortho = [[-1,0],[1,0],[0,-1],[0,1]];
  for (const [dr, dc] of ortho) {
    let r = tr + dr, c = tc + dc;
    while (inBounds(r, c)) {
      const p = board[r][c];
      if (p) {
        if (p.color === byColor && (p.type === 'R' || p.type === 'Q')) return true;
        break;
      }
      r += dr; c += dc;
    }
  }
  return false;
}

function isInCheck(board, color) {
  const k = findKing(board, color);
  if (!k) return false;
  return isSquareAttacked(board, k.r, k.c, color === 'w' ? 'b' : 'w');
}

function applyMoveRaw(board, m, enPassant) {
  const nb = cloneBoard(board);
  const p = nb[m.fr][m.fc];
  nb[m.fr][m.fc] = null;
  let captured = nb[m.tr][m.tc];

  if (p.type === 'P' && enPassant && m.tr === enPassant.r && m.tc === enPassant.c && !captured) {
    captured = nb[m.fr][m.tc];
    nb[m.fr][m.tc] = null;
  }
  if (p.type === 'P' && (m.tr === 0 || m.tr === 7)) {
    p.type = 'Q';
  }
  if (p.type === 'K' && Math.abs(m.tc - m.fc) === 2) {
    if (m.tc === 6) {
      nb[m.tr][5] = nb[m.tr][7];
      nb[m.tr][7] = null;
    } else if (m.tc === 2) {
      nb[m.tr][3] = nb[m.tr][0];
      nb[m.tr][0] = null;
    }
  }
  nb[m.tr][m.tc] = p;
  return { board: nb, captured };
}

function getPseudoMovesForSquare(board, r, c, castling, enPassant) {
  const p = board[r][c];
  if (!p) return [];
  const moves = [];
  const enemy = p.color === 'w' ? 'b' : 'w';

  if (p.type === 'P') {
    const dir = p.color === 'w' ? -1 : 1;
    const startRow = p.color === 'w' ? 6 : 1;
    if (inBounds(r + dir, c) && !board[r + dir][c]) {
      moves.push({ fr: r, fc: c, tr: r + dir, tc: c });
      if (r === startRow && !board[r + 2 * dir][c]) {
        moves.push({ fr: r, fc: c, tr: r + 2 * dir, tc: c, doublePush: true });
      }
    }
    for (const dc of [-1, 1]) {
      const nr = r + dir, nc = c + dc;
      if (!inBounds(nr, nc)) continue;
      if (board[nr][nc] && board[nr][nc].color === enemy) {
        moves.push({ fr: r, fc: c, tr: nr, tc: nc });
      } else if (enPassant && nr === enPassant.r && nc === enPassant.c) {
        moves.push({ fr: r, fc: c, tr: nr, tc: nc, ep: true });
      }
    }
  } else if (p.type === 'N') {
    for (const [dr, dc] of [[-2,-1],[-2,1],[-1,-2],[-1,2],[1,-2],[1,2],[2,-1],[2,1]]) {
      const nr = r + dr, nc = c + dc;
      if (inBounds(nr, nc) && (!board[nr][nc] || board[nr][nc].color === enemy)) {
        moves.push({ fr: r, fc: c, tr: nr, tc: nc });
      }
    }
  } else if (p.type === 'B' || p.type === 'R' || p.type === 'Q') {
    const dirs = [];
    if (p.type !== 'R') dirs.push([-1,-1],[-1,1],[1,-1],[1,1]);
    if (p.type !== 'B') dirs.push([-1,0],[1,0],[0,-1],[0,1]);
    for (const [dr, dc] of dirs) {
      let nr = r + dr, nc = c + dc;
      while (inBounds(nr, nc)) {
        const t = board[nr][nc];
        if (!t) moves.push({ fr: r, fc: c, tr: nr, tc: nc });
        else {
          if (t.color === enemy) moves.push({ fr: r, fc: c, tr: nr, tc: nc });
          break;
        }
        nr += dr; nc += dc;
      }
    }
  } else if (p.type === 'K') {
    for (let dr = -1; dr <= 1; dr++) {
      for (let dc = -1; dc <= 1; dc++) {
        if (!dr && !dc) continue;
        const nr = r + dr, nc = c + dc;
        if (inBounds(nr, nc) && (!board[nr][nc] || board[nr][nc].color === enemy)) {
          moves.push({ fr: r, fc: c, tr: nr, tc: nc });
        }
      }
    }
    const row = p.color === 'w' ? 7 : 0;
    if (r === row && c === 4 && !isSquareAttacked(board, row, 4, enemy)) {
      if (castling?.[p.color + 'K'] && !board[row][5] && !board[row][6] &&
          board[row][7]?.type === 'R' && board[row][7]?.color === p.color &&
          !isSquareAttacked(board, row, 5, enemy) && !isSquareAttacked(board, row, 6, enemy)) {
        moves.push({ fr: row, fc: 4, tr: row, tc: 6, castle: 'K' });
      }
      if (castling?.[p.color + 'Q'] && !board[row][3] && !board[row][2] && !board[row][1] &&
          board[row][0]?.type === 'R' && board[row][0]?.color === p.color &&
          !isSquareAttacked(board, row, 3, enemy) && !isSquareAttacked(board, row, 2, enemy)) {
        moves.push({ fr: row, fc: 4, tr: row, tc: 2, castle: 'Q' });
      }
    }
  }
  return moves;
}

function getLegalMoves(board, color, castling, enPassant) {
  const all = [];
  for (let r = 0; r < 8; r++) {
    for (let c = 0; c < 8; c++) {
      if (board[r][c]?.color === color) {
        const pm = getPseudoMovesForSquare(board, r, c, castling, enPassant);
        for (const m of pm) {
          const { board: nb } = applyMoveRaw(board, m, enPassant);
          if (!isInCheck(nb, color)) all.push(m);
        }
      }
    }
  }
  return all;
}

function countMaterial(board, color) {
  let sum = 0;
  for (let r = 0; r < 8; r++) {
    for (let c = 0; c < 8; c++) {
      const p = board[r][c];
      if (p && p.color === color && p.type !== 'K') sum += PIECE_VALUES[p.type] || 0;
    }
  }
  return sum;
}

function chooseNpcMove(room, color) {
  const moves = getLegalMoves(room.board, color, room.castling, room.enPassant);
  if (!moves.length) return null;
  const enemy = color === 'w' ? 'b' : 'w';
  let bestScore = -99999;
  let bestMoves = [];

  for (const m of moves) {
    const moved = room.board[m.fr][m.fc];
    const { board: nb, captured } = applyMoveRaw(room.board, m, room.enPassant);
    let score = Math.random() * 0.4;
    if (captured) score += (PIECE_VALUES[captured.type] || 1) * 10 - (PIECE_VALUES[moved.type] || 1) * 0.5;
    if (isInCheck(nb, enemy)) score += 6;
    if (m.tr >= 2 && m.tr <= 5 && m.tc >= 2 && m.tc <= 5) score += 0.8;
    if (moved.type === 'P' && (m.tr === 0 || m.tr === 7)) score += 8;
    if (isSquareAttacked(nb, m.tr, m.tc, enemy)) score -= (PIECE_VALUES[moved.type] || 1) * 5;
    if (score > bestScore) {
      bestScore = score;
      bestMoves = [m];
    } else if (Math.abs(score - bestScore) < 0.05) {
      bestMoves.push(m);
    }
  }
  return bestMoves[Math.floor(Math.random() * bestMoves.length)];
}

function buildTurnOrder(mode, players) {
  const def = MODES[mode] || MODES['all'];
  const n = def.slotsPerTeam;
  const order = [];
  const whites = [];
  const blacks = [];

  if (mode === 'all') {
    players.forEach((p, idx) => {
      if (p.side === 'w') whites.push(p);
      else blacks.push(p);
    });
    for (let i = whites.length; i < n; i++) {
      whites.push({ id: `npc-w-${i + 1}`, name: `Бот Белый ${i + 1}`, side: 'w', isNpc: true, aura: 0, connected: true });
    }
    for (let i = blacks.length; i < n; i++) {
      blacks.push({ id: `npc-b-${i + 1}`, name: `Бот Чёрный ${i + 1}`, side: 'b', isNpc: true, aura: 0, connected: true });
    }
  } else {
    for (let i = 0; i < n; i++) {
      const p = players[i];
      if (p) whites.push(p);
      else whites.push({ id: `npc-w-${i + 1}`, name: `НПС Белый ${i + 1}`, side: 'w', isNpc: true, aura: 0, connected: true });
      blacks.push({ id: `npc-b-${i + 1}`, name: `НПС Чёрный ${i + 1}`, side: 'b', isNpc: true, aura: 0, connected: true });
    }
  }

  for (let i = 0; i < n; i++) {
    order.push({ ...whites[i], slotLabel: `Белые #${i + 1}` });
    order.push({ ...blacks[i], slotLabel: `Чёрные #${i + 1}` });
  }
  return order;
}

function createRoom(mode, creatorName) {
  const code = genCode();
  const validMode = MODES[mode] ? mode : 'all';
  const host = {
    id: crypto.randomUUID(),
    token: crypto.randomUUID(),
    name: sanitizeName(creatorName),
    side: 'w',
    isNpc: false,
    aura: 0,
    connected: true,
    streams: new Set()
  };
  const room = {
    code,
    mode: validMode,
    hostId: host.id,
    started: false,
    finished: false,
    winnerText: '',
    players: [host],
    turnOrder: [],
    turnIdx: 0,
    board: initialBoard(),
    castling: { wK: true, wQ: true, bK: true, bQ: true },
    enPassant: null,
    lastMove: null,
    lastEvent: null,
    logs: [],
    emptySince: null,
    npcTimer: null
  };
  rooms.set(code, room);
  addLog(room, `🎮 Комната ${code} создана (${MODES[validMode].label})`);
  return { room, player: host };
}

function addLog(room, text) {
  room.logs.unshift({ id: crypto.randomBytes(3).toString('hex'), text });
  if (room.logs.length > 30) room.logs.length = 30;
}

function sendSSE(res, event, data) {
  try {
    const prefix = event ? `event: ${event}\n` : '';
    res.write(`${prefix}data: ${JSON.stringify(data)}\n\n`);
  } catch {}
}

function serializeRoom(room) {
  const curSlot = room.turnOrder[room.turnIdx] || null;
  const activeColor = curSlot ? curSlot.side : 'w';
  return {
    code: room.code,
    mode: room.mode,
    modeLabel: MODES[room.mode].label,
    hostId: room.hostId,
    started: room.started,
    finished: room.finished,
    winnerText: room.winnerText,
    activeColor,
    turnIdx: room.turnIdx,
    turnOrder: room.turnOrder.map((t) => {
      const live = room.players.find((p) => p.id === t.id);
      return {
        id: t.id,
        name: live ? live.name : t.name,
        side: t.side,
        isNpc: t.isNpc,
        aura: live ? live.aura : (t.aura || 0),
        slotLabel: t.slotLabel,
        connected: live ? live.connected : true
      };
    }),
    players: room.players.map((p) => ({
      id: p.id,
      name: p.name,
      side: p.side,
      aura: p.aura,
      connected: p.connected
    })),
    board: room.board,
    castling: room.castling,
    enPassant: room.enPassant,
    lastMove: room.lastMove,
    lastEvent: room.lastEvent,
    logs: room.logs
  };
}

function broadcast(room) {
  const payload = { type: 'state', room: serializeRoom(room) };
  for (const p of room.players) {
    for (const res of p.streams) sendSSE(res, null, payload);
  }
}

function coordName(r, c) {
  return 'abcdefgh'[c] + (8 - r);
}

function executeMove(room, actor, move) {
  const color = actor.side;
  const enemy = color === 'w' ? 'b' : 'w';
  const movedPiece = room.board[move.fr][move.fc];
  if (!movedPiece || movedPiece.color !== color) return false;

  const { board: nb, captured } = applyMoveRaw(room.board, move, room.enPassant);
  const gaveCheck = isInCheck(nb, enemy);
  const promoted = movedPiece.type === 'P' && (move.tr === 0 || move.tr === 7);

  // Update castling rights
  if (movedPiece.type === 'K') {
    room.castling[color + 'K'] = false;
    room.castling[color + 'Q'] = false;
  }
  if (move.fr === 7 && move.fc === 0 || move.tr === 7 && move.tc === 0) room.castling.wQ = false;
  if (move.fr === 7 && move.fc === 7 || move.tr === 7 && move.tc === 7) room.castling.wK = false;
  if (move.fr === 0 && move.fc === 0 || move.tr === 0 && move.tc === 0) room.castling.bQ = false;
  if (move.fr === 0 && move.fc === 7 || move.tr === 0 && move.tc === 7) room.castling.bK = false;

  // En passant target
  if (movedPiece.type === 'P' && Math.abs(move.tr - move.fr) === 2) {
    room.enPassant = { r: (move.fr + move.tr) / 2, c: move.fc };
  } else {
    room.enPassant = null;
  }

  room.board = nb;
  room.lastMove = { fr: move.fr, fc: move.fc, tr: move.tr, tc: move.tc };

  // Aura calculation
  let auraDelta = 0;
  let reason = 'Ход';
  const movedTypeAfter = promoted ? 'Q' : movedPiece.type;
  if (captured) {
    auraDelta += Math.max(1, Math.min(5, Math.ceil((PIECE_VALUES[captured.type] || 1) / 2)));
    reason = `Срубил ${PIECE_NAMES[captured.type]}`;
  }
  if (promoted) {
    auraDelta += 4;
    reason = 'Превращение в Ферзя!';
  }
  if (gaveCheck) {
    auraDelta += 2;
    reason = captured ? `${reason} + ШАХ!` : 'ШАХ!';
  }
  if (move.castle) {
    auraDelta += 1;
    reason = 'Рокировка';
  }
  // Check if player blundered their moved piece for free
  const hanging = isSquareAttacked(nb, move.tr, move.tc, enemy);
  if (hanging && !captured && movedTypeAfter !== 'P') {
    auraDelta -= Math.max(2, Math.min(5, Math.ceil((PIECE_VALUES[movedTypeAfter] || 2) / 2)));
    reason = `Подставил ${PIECE_NAMES[movedTypeAfter]} под бой!`;
  } else if (!captured && !gaveCheck && !promoted && !move.castle) {
    // Center control gives +1 aura; passive edge/retreat can give -1 aura in "all" mode
    const center = move.tr >= 2 && move.tr <= 5 && move.tc >= 2 && move.tc <= 5;
    if (center) {
      auraDelta += 1;
      reason = 'Контроль центра';
    } else if (room.mode === 'all') {
      auraDelta = -1;
      reason = 'Слабый ход';
    }
  }

  // Update actor aura
  const livePlayer = room.players.find((p) => p.id === actor.id);
  const newAura = (livePlayer ? livePlayer.aura : (actor.aura || 0)) + auraDelta;
  if (livePlayer) livePlayer.aura = newAura;
  const slotObj = room.turnOrder[room.turnIdx];
  if (slotObj) slotObj.aura = newAura;

  // Check endgame
  const enemyMoves = getLegalMoves(room.board, enemy, room.castling, room.enPassant);
  if (enemyMoves.length === 0) {
    room.finished = true;
    if (gaveCheck) {
      auraDelta += 5;
      if (livePlayer) livePlayer.aura += 5;
      if (slotObj) slotObj.aura += 5;
      room.winnerText = color === 'w' ? 'Победили БЕЛЫЕ! (МАТ)' : 'Победили ЧЁРНЫЕ! (МАТ)';
      reason = 'МАТ!';
    } else {
      room.winnerText = 'Ничья (ПАТ)';
      reason = 'ПАТ';
    }
  }

  const totalAura = livePlayer ? livePlayer.aura : (slotObj?.aura || 0);
  room.lastEvent = {
    seq: Date.now() + Math.random(),
    actorName: livePlayer ? livePlayer.name : actor.name,
    actorSide: color,
    pieceType: movedTypeAfter,
    pieceColor: color,
    from: coordName(move.fr, move.fc),
    to: coordName(move.tr, move.tc),
    tr: move.tr,
    tc: move.tc,
    auraDelta,
    totalAura,
    reason,
    isWin: totalAura >= 1,
    isLoss: totalAura < 0,
    editLevel: Math.min(5, Math.max(1, Math.abs(totalAura))),
    showEdit: room.mode === 'all' || Math.abs(auraDelta) >= 1
  };

  addLog(room, `${color === 'w' ? '⚪' : '⚫'} ${room.lastEvent.actorName}: ${PIECE_NAMES[movedTypeAfter]} ${coordName(move.fr, move.fc)}→${coordName(move.tr, move.tc)} (${auraDelta >= 0 ? '+' : ''}${auraDelta} аура)`);

  if (!room.finished) {
    room.turnIdx = (room.turnIdx + 1) % room.turnOrder.length;
    scheduleNpcIfNeeded(room);
  }
  return true;
}

function scheduleNpcIfNeeded(room) {
  if (room.npcTimer) {
    clearTimeout(room.npcTimer);
    room.npcTimer = null;
  }
  if (!room.started || room.finished) return;
  const cur = room.turnOrder[room.turnIdx];
  if (!cur || !cur.isNpc) return;
  room.npcTimer = setTimeout(() => {
    room.npcTimer = null;
    if (!room.started || room.finished) return;
    const nowSlot = room.turnOrder[room.turnIdx];
    if (!nowSlot || !nowSlot.isNpc) return;
    const m = chooseNpcMove(room, nowSlot.side);
    if (!m) {
      room.finished = true;
      room.winnerText = 'Игра окончена';
      broadcast(room);
      return;
    }
    executeMove(room, nowSlot, m);
    broadcast(room);
  }, 1100);
}

function handleAction(body) {
  const action = String(body?.action || '');

  if (action === 'createRoom') {
    const { room, player } = createRoom(body.mode, body.nickname);
    return { ok: true, code: room.code, playerId: player.id, token: player.token, room: serializeRoom(room) };
  }

  if (action === 'joinRoom') {
    const code = String(body.code || '').trim().toUpperCase();
    const room = rooms.get(code);
    if (!room) return { ok: false, error: 'Комната не найдена' };
    if (body.token) {
      const existing = room.players.find((p) => p.token === body.token);
      if (existing) {
        existing.connected = true;
        room.emptySince = null;
        return { ok: true, code, playerId: existing.id, token: existing.token, room: serializeRoom(room) };
      }
    }
    if (room.started) return { ok: false, error: 'Игра уже началась' };
    const maxHumans = room.mode === 'all' ? 6 : MODES[room.mode].slotsPerTeam;
    if (room.players.length >= maxHumans) return { ok: false, error: `Максимум игроков для этого режима: ${maxHumans}` };

    const side = room.mode === 'all'
      ? (room.players.filter((p) => p.side === 'w').length <= room.players.filter((p) => p.side === 'b').length ? 'w' : 'b')
      : 'w';

    const player = {
      id: crypto.randomUUID(),
      token: crypto.randomUUID(),
      name: sanitizeName(body.nickname),
      side,
      isNpc: false,
      aura: 0,
      connected: true,
      streams: new Set()
    };
    room.players.push(player);
    room.emptySince = null;
    addLog(room, `➕ ${player.name} присоединился (${side === 'w' ? 'Белые' : 'Чёрные'})`);
    broadcast(room);
    return { ok: true, code, playerId: player.id, token: player.token, room: serializeRoom(room) };
  }

  const code = String(body.code || '').trim().toUpperCase();
  const room = rooms.get(code);
  if (!room) return { ok: false, error: 'Комната не найдена' };
  const player = room.players.find((p) => p.token === body.token);
  if (!player) return { ok: false, error: 'Сессия не найдена' };

  switch (action) {
    case 'switchSide':
      if (room.started || room.mode !== 'all') return { ok: false };
      const targetSide = player.side === 'w' ? 'b' : 'w';
      if (room.players.filter((p) => p.side === targetSide).length >= 3) {
        return { ok: false, error: 'В этой команде уже 3 игрока' };
      }
      player.side = targetSide;
      broadcast(room);
      return { ok: true };

    case 'startGame':
      if (room.hostId !== player.id || room.started) return { ok: false };
      room.board = initialBoard();
      room.castling = { wK: true, wQ: true, bK: true, bQ: true };
      room.enPassant = null;
      room.lastMove = null;
      room.lastEvent = null;
      room.finished = false;
      room.winnerText = '';
      room.players.forEach((p) => { p.aura = 0; });
      room.turnOrder = buildTurnOrder(room.mode, room.players);
      room.turnIdx = 0;
      room.started = true;
      addLog(room, `🚀 Игра началась! Режим: ${MODES[room.mode].label}`);
      scheduleNpcIfNeeded(room);
      broadcast(room);
      return { ok: true };

    case 'restartGame':
      if (room.hostId !== player.id) return { ok: false };
      if (room.npcTimer) { clearTimeout(room.npcTimer); room.npcTimer = null; }
      room.board = initialBoard();
      room.castling = { wK: true, wQ: true, bK: true, bQ: true };
      room.enPassant = null;
      room.lastMove = null;
      room.lastEvent = null;
      room.finished = false;
      room.winnerText = '';
      room.players.forEach((p) => { p.aura = 0; });
      room.turnOrder = buildTurnOrder(room.mode, room.players);
      room.turnIdx = 0;
      room.started = true;
      addLog(room, '🔄 Новая партия!');
      scheduleNpcIfNeeded(room);
      broadcast(room);
      return { ok: true };

    case 'move': {
      if (!room.started || room.finished) return { ok: false };
      const curSlot = room.turnOrder[room.turnIdx];
      if (!curSlot || curSlot.isNpc || curSlot.id !== player.id) {
        return { ok: false, error: 'Сейчас не твой ход!' };
      }
      const fr = Number(body.fr), fc = Number(body.fc), tr = Number(body.tr), tc = Number(body.tc);
      const legal = getLegalMoves(room.board, player.side, room.castling, room.enPassant);
      const match = legal.find((m) => m.fr === fr && m.fc === fc && m.tr === tr && m.tc === tc);
      if (!match) return { ok: false, error: 'Недопустимый ход!' };
      executeMove(room, player, match);
      broadcast(room);
      return { ok: true };
    }

    case 'leaveRoom':
      for (const r of player.streams) { try { r.end(); } catch {} }
      player.streams.clear();
      if (!room.started) {
        room.players = room.players.filter((p) => p.id !== player.id);
        if (room.hostId === player.id) room.hostId = room.players[0]?.id || null;
        if (room.players.length === 0) { rooms.delete(room.code); return { ok: true }; }
      } else {
        player.connected = false;
      }
      broadcast(room);
      return { ok: true };

    default:
      return { ok: false, error: 'Неизвестное действие' };
  }
}

function sendJSON(res, status, obj) {
  res.writeHead(status, { 'Content-Type': 'application/json; charset=utf-8' });
  res.end(JSON.stringify(obj));
}

const server = http.createServer((req, res) => {
  const url = new URL(req.url, 'http://localhost');

  if (req.method === 'GET' && url.pathname === '/') {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' });
    res.end(INDEX_HTML);
    return;
  }
  if (req.method === 'GET' && url.pathname === '/health') {
    sendJSON(res, 200, { ok: true });
    return;
  }
  if (req.method === 'GET' && url.pathname === '/events') {
    const code = (url.searchParams.get('code') || '').trim().toUpperCase();
    const token = url.searchParams.get('token') || '';
    const room = rooms.get(code);
    const player = room ? room.players.find((p) => p.token === token) : null;

    res.writeHead(200, {
      'Content-Type': 'text/event-stream; charset=utf-8',
      'Cache-Control': 'no-cache, no-transform',
      'Connection': 'keep-alive',
      'X-Accel-Buffering': 'no'
    });
    res.flushHeaders?.();

    if (!room || !player) {
      sendSSE(res, 'fatal', { error: 'Комната не найдена' });
      res.end();
      return;
    }
    player.connected = true;
    room.emptySince = null;
    player.streams.add(res);
    res.write('retry: 2000\n\n');
    sendSSE(res, null, { type: 'state', playerId: player.id, room: serializeRoom(room) });
    broadcast(room);

    const ping = setInterval(() => { try { res.write(': ping\n\n'); } catch {} }, 20000);
    const cleanup = () => {
      clearInterval(ping);
      player.streams.delete(res);
      if (player.streams.size === 0) {
        player.connected = false;
        if (room.players.every((p) => !p.connected)) room.emptySince = Date.now();
        broadcast(room);
      }
    };
    res.on('close', cleanup);
    req.on('aborted', cleanup);
    return;
  }
  if (req.method === 'POST' && url.pathname === '/api') {
    let raw = '';
    req.on('data', (c) => { raw += c; if (raw.length > 16384) req.destroy(); });
    req.on('end', () => {
      try { sendJSON(res, 200, handleAction(JSON.parse(raw || '{}'))); }
      catch { sendJSON(res, 400, { ok: false, error: 'Ошибка запроса' }); }
    });
    return;
  }
  res.writeHead(404);
  res.end('Not found');
});

setInterval(() => {
  const now = Date.now();
  for (const [code, r] of rooms.entries()) {
    if (r.emptySince && now - r.emptySince > 30 * 60 * 1000) {
      if (r.npcTimer) clearTimeout(r.npcTimer);
      rooms.delete(code);
    }
  }
}, 5 * 60 * 1000);

const PORT = process.env.PORT || 3000;
server.listen(PORT, '0.0.0.0', () => console.log(`Aura Chess server running on port ${PORT}`));