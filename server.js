'use strict';
// =====================================================
//  픽셀 렐름 온라인 - 도트 멀티플레이 RPG 서버
//  (Render 배포용: node server.js, PORT 환경변수 사용)
// =====================================================
const http = require('http'), fs = require('fs'), path = require('path'), crypto = require('crypto');
const { WebSocketServer } = require('ws');

const PORT = process.env.PORT || 3000;
const SECRET = process.env.SAVE_SECRET || 'pixel-realm-secret-please-change';
const SEED = (Number(process.env.WORLD_SEED) || 777) | 0;
const TS = 16, W = 160, H = 120, CX = 80, CY = 60, TOWN_R = 11;
const SPEED = 92;

/* ---------------- 정적 파일 ---------------- */
const PUB = path.join(__dirname, 'public');
const MIME = { '.html': 'text/html; charset=utf-8', '.js': 'text/javascript', '.css': 'text/css', '.png': 'image/png', '.ico': 'image/x-icon' };
const server = http.createServer((req, res) => {
  let u = decodeURIComponent((req.url || '/').split('?')[0]);
  if (u === '/') u = '/index.html';
  if (u === '/health') { res.writeHead(200); return res.end('ok'); }
  const f = path.join(PUB, path.normalize(u));
  if (!f.startsWith(PUB)) { res.writeHead(403); return res.end(); }
  fs.readFile(f, (e, d) => {
    if (e) { res.writeHead(404); return res.end('not found'); }
    res.writeHead(200, { 'Content-Type': MIME[path.extname(f)] || 'application/octet-stream' });
    res.end(d);
  });
});

/* ---------------- 노이즈 / 난수 ---------------- */
function h2(x, y, s) { let h = (Math.imul(x | 0, 374761393) + Math.imul(y | 0, 668265263) + Math.imul(s | 0, 982451653)) | 0; h = Math.imul(h ^ (h >>> 13), 1274126177); h ^= h >>> 16; return (h >>> 0) / 4294967296; }
function vn(x, y, s) { const xi = Math.floor(x), yi = Math.floor(y), xf = x - xi, yf = y - yi, u = xf * xf * (3 - 2 * xf), v = yf * yf * (3 - 2 * yf); const a = h2(xi, yi, s), b = h2(xi + 1, yi, s), c = h2(xi, yi + 1, s), d = h2(xi + 1, yi + 1, s); return a + (b - a) * u + (c - a) * v + (a - b - c + d) * u * v; }
function fbm(x, y, s) { let t = 0, a = .5, f = 1, n = 0; for (let i = 0; i < 4; i++) { t += vn(x * f, y * f, s + i * 131) * a; n += a; a *= .5; f *= 2; } return t / n; }
function mkrng(seed) { let a = seed | 0; return () => { a = a + 0x6D2B79F5 | 0; let t = Math.imul(a ^ a >>> 15, 1 | a); t = t + Math.imul(t ^ t >>> 7, 61 | t) ^ t; return ((t ^ t >>> 14) >>> 0) / 4294967296; }; }
const R = mkrng(SEED * 7 + 3);
const rnd = (a, b) => a + Math.random() * (b - a);
const ri = (a, b) => Math.floor(rnd(a, b + 1));
const pick = a => a[Math.floor(Math.random() * a.length)];

/* ---------------- 월드 생성 ---------------- */
const WATER = 0, GRASS = 1, FOREST = 2, SAND = 3, SNOW = 4, SWAMP = 5, ASH = 6, LAVA = 7, STONE = 8, MOUNT = 9, ROAD = 10, BRIDGE = 11;
const MEADOW = 0, FORESTB = 1, DESERT = 2, SNOWB = 3, SWAMPB = 4, VOLC = 5, TOWN = 6;
const BLOCK = new Set([WATER, LAVA, MOUNT]);
const tiles = new Uint8Array(W * H), biome = new Uint8Array(W * H);
for (let y = 0; y < H; y++) for (let x = 0; x < W; x++) {
  const i = y * W + x, nx = (x - CX) / CX, ny = (y - CY) / CY, d = Math.hypot(nx, ny), td = Math.hypot(x - CX, y - CY);
  let ang = Math.atan2(ny, nx) * 180 / Math.PI + (fbm(x / 18, y / 18, SEED + 7) - .5) * 80;
  if (ang > 180) ang -= 360; if (ang < -180) ang += 360;
  const dd = d + (fbm(x / 10, y / 10, SEED + 3) - .5) * .18;
  let b;
  if (td < TOWN_R) b = TOWN; else if (dd < .36) b = MEADOW;
  else if (ang >= -140 && ang < -45) b = SNOWB;
  else if (ang >= -45 && ang < 20) b = DESERT;
  else if (ang >= 20 && ang < 75) b = dd > .48 ? VOLC : DESERT;
  else if (ang >= 75 && ang < 145) b = SWAMPB;
  else b = FORESTB;
  let t = [GRASS, FOREST, SAND, SNOW, SWAMP, ASH, GRASS][b];
  if (b === TOWN) t = td < 7.5 ? STONE : GRASS;
  else {
    const e = fbm(x / 12, y / 12, SEED + 1);
    if (e < .34) t = b === VOLC ? LAVA : WATER;
    else if (e > .67) t = MOUNT;
    else if (b === SWAMPB && fbm(x / 4, y / 4, SEED + 11) > .62) t = WATER;
  }
  if (x < 2 || y < 2 || x >= W - 2 || y >= H - 2) t = WATER;
  tiles[i] = t; biome[i] = b;
}
// 십자 도로 + 다리
function road(x, y) { const i = y * W + x; if (biome[i] === TOWN) { tiles[i] = STONE; return; } tiles[i] = (tiles[i] === WATER || tiles[i] === LAVA) ? BRIDGE : ROAD; }
for (let x = 3; x < W - 3; x++) { road(x, CY - 1); road(x, CY); }
for (let y = 3; y < H - 3; y++) { road(CX - 1, y); road(CX, y); }

const tileAt = (px, py) => { const tx = px / TS | 0, ty = py / TS | 0; if (tx < 0 || ty < 0 || tx >= W || ty >= H) return WATER; return tiles[ty * W + tx]; };
const biomeAt = (px, py) => { const tx = Math.max(0, Math.min(W - 1, px / TS | 0)), ty = Math.max(0, Math.min(H - 1, py / TS | 0)); return biome[ty * W + tx]; };
const walk = (px, py) => !BLOCK.has(tileAt(px, py));
const inTown = (px, py) => Math.hypot(px / TS - CX, py / TS - CY) < TOWN_R;
const normDist = (px, py) => Math.hypot((px / TS - CX) / CX, (py / TS - CY) / CY);

/* ---------------- 지역 ---------------- */
const RC = 20, RW = W / RC, RH = H / RC, TOWN_RID = RW * RH;
const NAMES = [
  ['햇살 들판', '바람 언덕', '민들레 평원', '양치기 초원', '황금 밀밭', '고요한 들녘', '나비 언덕', '푸른 목초지'],
  ['속삭이는 숲', '이끼 낀 숲길', '늑대 골짜기', '고목 숲', '그늘진 수풀', '사냥꾼의 숲', '안개 숲', '뿌리 깊은 숲', '부엉이 숲', '버섯 숲'],
  ['붉은 모래언덕', '전갈 협곡', '잊힌 오아시스', '태양의 사막', '바람 깎인 암반', '유리 사막', '해골 평원', '신기루 계곡', '모래폭풍 언덕', '구리 협곡'],
  ['서리 고원', '얼음 호수', '눈보라 능선', '백색 협곡', '수정 빙원', '침묵의 설원', '빙하 계곡', '겨울 왕관', '늑대별 설원', '얼어붙은 폭포'],
  ['썩은 늪', '안개 습지', '망자의 늪', '독버섯 군락', '검은 수렁', '개구리 연못', '가라앉은 사원', '이끼 늪지', '거머리 웅덩이', '잿빛 갈대밭'],
  ['용암 균열', '잿빛 황야', '불꽃 심장부', '화염 제단', '흑요석 평원', '용의 둥지', '유황 분지', '타오르는 협곡'],
];
const BIOME_NAME = ['초원', '숲', '사막', '설원', '늪지', '화산 (무법지대)', '마을'];
const regions = [];
{
  const pools = NAMES.map(a => { const c = a.slice(); for (let i = c.length - 1; i > 0; i--) { const j = Math.floor(R() * (i + 1));[c[i], c[j]] = [c[j], c[i]]; } return c; });
  const used = [0, 0, 0, 0, 0, 0];
  for (let cy = 0; cy < RH; cy++) for (let cx = 0; cx < RW; cx++) {
    const cnt = [0, 0, 0, 0, 0, 0, 0];
    for (let y = cy * RC; y < cy * RC + RC; y++) for (let x = cx * RC; x < cx * RC + RC; x++) { const t = tiles[y * W + x]; if (t !== WATER) cnt[biome[y * W + x]]++; }
    cnt[TOWN] = 0;
    let b = 0; for (let k = 1; k < 6; k++) if (cnt[k] > cnt[b]) b = k;
    const pool = pools[b]; const nm = used[b] < pool.length ? pool[used[b]] : pool[used[b] % pool.length] + ' ' + (Math.floor(used[b] / pool.length) + 1);
    used[b]++;
    regions.push({ id: regions.length, n: nm, b });
  }
  regions.push({ id: TOWN_RID, n: '시작의 마을 아르덴', b: TOWN });
}
function regionAt(px, py) { const tx = px / TS, ty = py / TS; if (Math.hypot(tx - CX, ty - CY) < TOWN_R) return TOWN_RID; return Math.min(RH - 1, Math.max(0, ty / RC | 0)) * RW + Math.min(RW - 1, Math.max(0, tx / RC | 0)); }

/* ---------------- 데이터 정의 ---------------- */
const ITEMS = {
  wood: { n: '나무', t: 'mat', v: 2, c: '#9a6a3a' }, stone: { n: '돌', t: 'mat', v: 2, c: '#9a9aa4' },
  iron: { n: '철광석', t: 'mat', v: 6, c: '#c9a58a' }, gold_ore: { n: '금광석', t: 'mat', v: 15, c: '#ffd24a' },
  herb: { n: '약초', t: 'mat', v: 3, c: '#5ccf55' }, gel: { n: '슬라임 젤', t: 'mat', v: 3, c: '#8ef08e' },
  hide: { n: '늑대 가죽', t: 'mat', v: 5, c: '#b08060' }, stinger: { n: '전갈 독침', t: 'mat', v: 8, c: '#d07a30' },
  crystal: { n: '얼음 수정', t: 'mat', v: 12, c: '#8fe0ff' }, moss: { n: '늪 이끼', t: 'mat', v: 10, c: '#6f8f4a' },
  ember: { n: '불씨 결정', t: 'mat', v: 18, c: '#ff6a2a' }, scale: { n: '용의 비늘', t: 'mat', v: 120, c: '#c0302a' },
  potion: { n: '회복 물약', t: 'use', heal: 60, v: 8, c: '#ff4a5a', d: '체력 60 회복' },
  hipotion: { n: '상급 회복 물약', t: 'use', heal: 180, v: 25, c: '#d84aff', d: '체력 180 회복' },
  elixir: { n: '불사조 엘릭서', t: 'use', heal: 99999, v: 70, c: '#ffb02a', d: '체력 완전 회복' },
  wsword: { n: '나무 검', t: 'weapon', atk: 4, v: 5, lv: 1, c: '#b0804a' },
  ssword: { n: '돌 검', t: 'weapon', atk: 8, v: 12, lv: 3, c: '#a8a8b0' },
  isword: { n: '철 검', t: 'weapon', atk: 14, v: 35, lv: 6, c: '#dfe4ea' },
  gsword: { n: '황금 장검', t: 'weapon', atk: 19, v: 80, lv: 9, c: '#ffd24a' },
  csword: { n: '수정 검', t: 'weapon', atk: 25, v: 120, lv: 12, c: '#8fe0ff' },
  esword: { n: '화염 대검', t: 'weapon', atk: 34, v: 250, lv: 16, c: '#ff6a2a' },
  dsword: { n: '용살검', t: 'weapon', atk: 50, v: 900, lv: 20, c: '#ff3040' },
  wbow: { n: '나무 활', t: 'weapon', bow: 1, atk: 4, v: 6, lv: 1, c: '#b0804a' },
  hbow: { n: '사냥꾼의 활', t: 'weapon', bow: 1, atk: 11, v: 40, lv: 5, c: '#7a5a3a' },
  cbow: { n: '수정 활', t: 'weapon', bow: 1, atk: 22, v: 130, lv: 12, c: '#8fe0ff' },
  ebow: { n: '화염 장궁', t: 'weapon', bow: 1, atk: 30, v: 260, lv: 16, c: '#ff6a2a' },
  larmor: { n: '가죽 갑옷', t: 'armor', def: 3, v: 14, lv: 2, c: '#9a6a44' },
  iarmor: { n: '철 갑옷', t: 'armor', def: 7, v: 50, lv: 6, c: '#b8bec8' },
  marmor: { n: '늪지 망토 갑옷', t: 'armor', def: 10, hp: 30, v: 90, lv: 10, c: '#5f7f44' },
  carmor: { n: '수정 갑옷', t: 'armor', def: 13, v: 150, lv: 12, c: '#7fd0f0' },
  earmor: { n: '화염 갑옷', t: 'armor', def: 19, v: 300, lv: 16, c: '#e0502a' },
  darmor: { n: '용린 갑옷', t: 'armor', def: 28, hp: 60, v: 1000, lv: 20, c: '#9a1c24' },
  charm: { n: '생명의 부적', t: 'acc', hp: 40, v: 30, lv: 3, c: '#5ccf55' },
  ring: { n: '독침 반지', t: 'acc', atk: 6, v: 60, lv: 7, c: '#d07a30' },
  goldring: { n: '황금 반지', t: 'acc', atk: 4, def: 4, hp: 30, v: 120, lv: 9, c: '#ffd24a' },
  frost: { n: '서리 목걸이', t: 'acc', def: 6, hp: 60, v: 160, lv: 12, c: '#8fe0ff' },
  heart: { n: '불꽃 심장', t: 'acc', atk: 12, hp: 50, v: 280, lv: 16, c: '#ff6a2a' },
  dragoneye: { n: '용의 눈', t: 'acc', atk: 18, def: 8, hp: 100, v: 1000, lv: 20, c: '#ff3040' },
};
const RECIPES = [
  { o: 'wsword', need: { wood: 5 } }, { o: 'wbow', need: { wood: 6, gel: 2 } },
  { o: 'potion', k: 2, need: { herb: 2, gel: 1 } }, { o: 'ssword', need: { wood: 3, stone: 6 } },
  { o: 'larmor', need: { hide: 6 } }, { o: 'charm', need: { herb: 4, gel: 3, hide: 2 } },
  { o: 'hbow', need: { wood: 8, hide: 4, iron: 2 } }, { o: 'isword', need: { wood: 4, iron: 6 } },
  { o: 'iarmor', need: { iron: 10, hide: 4 } }, { o: 'ring', need: { stinger: 5, iron: 3 } },
  { o: 'goldring', need: { gold_ore: 5, stinger: 3 } }, { o: 'gsword', need: { gold_ore: 6, iron: 6 } },
  { o: 'hipotion', k: 2, need: { herb: 4, crystal: 1, moss: 1 } }, { o: 'marmor', need: { moss: 8, iron: 6, hide: 4 } },
  { o: 'csword', need: { crystal: 8, iron: 6 } }, { o: 'cbow', need: { crystal: 6, wood: 10, hide: 4 } },
  { o: 'carmor', need: { crystal: 12, iron: 8 } }, { o: 'frost', need: { crystal: 6, gold_ore: 3 } },
  { o: 'esword', need: { ember: 10, iron: 10, crystal: 4 } }, { o: 'ebow', need: { ember: 8, crystal: 4, wood: 12 } },
  { o: 'earmor', need: { ember: 14, iron: 10 } }, { o: 'heart', need: { ember: 10, gold_ore: 6 } },
  { o: 'elixir', need: { herb: 6, ember: 2, crystal: 2 } },
  { o: 'dsword', need: { scale: 5, ember: 10, gold_ore: 10 } }, { o: 'darmor', need: { scale: 6, ember: 10, crystal: 10 } },
  { o: 'dragoneye', need: { scale: 3, gold_ore: 12, crystal: 8 } },
];
const SHOP = { potion: 20, hipotion: 70, wsword: 12, wbow: 15 };
const MON = {
  slime: { n: '슬라임', hp: 32, atk: 6, def: 0, spd: 38, xp: 9, g: [1, 4], drop: 'gel', ag: 90, base: 1 },
  wolf: { n: '숲 늑대', hp: 55, atk: 9, def: 2, spd: 72, xp: 16, g: [3, 7], drop: 'hide', ag: 140, base: 3 },
  scorpion: { n: '모래 전갈', hp: 80, atk: 13, def: 4, spd: 55, xp: 25, g: [5, 10], drop: 'stinger', ag: 120, base: 5 },
  spirit: { n: '얼음 정령', hp: 90, atk: 15, def: 5, spd: 48, xp: 32, g: [6, 12], drop: 'crystal', ag: 150, base: 9, rng: 'ice' },
  zombie: { n: '늪 망자', hp: 130, atk: 15, def: 7, spd: 42, xp: 34, g: [6, 13], drop: 'moss', ag: 110, base: 9 },
  imp: { n: '화염 임프', hp: 140, atk: 21, def: 9, spd: 66, xp: 48, g: [10, 20], drop: 'ember', ag: 160, base: 14, rng: 'fire' },
  dragon: { n: '고대 화염룡', hp: 4500, atk: 40, def: 14, spd: 46, xp: 2500, g: [500, 800], drop: 'scale', ag: 280, base: 24, rng: 'big', boss: 1 },
};
const BMON = ['slime', 'wolf', 'scorpion', 'spirit', 'zombie', 'imp'];
const AFFIX = [{ n: '광폭한', atk: 1.35 }, { n: '거대한', hp: 1.6 }, { n: '신속한', spd: 1.5 }, { n: '불굴의', def: 1.8, hp: 1.2 }, { n: '흡혈의', ls: .35 }];
const NODES = {
  tree: { n: '나무', hp: 5, item: 'wood', a: [2, 3], gx: 4 }, rock: { n: '바위', hp: 6, item: 'stone', a: [2, 3], gx: 4 },
  ore: { n: '철광맥', hp: 8, item: 'iron', a: [1, 2], gx: 8, extra: 'stone' }, herb: { n: '약초', hp: 1, item: 'herb', a: [1, 2], gx: 3 },
  crystal: { n: '수정 결정', hp: 8, item: 'crystal', a: [1, 2], gx: 10 }, gold: { n: '금광맥', hp: 10, item: 'gold_ore', a: [1, 2], gx: 14 },
  pine: { n: '눈 덮인 전나무', hp: 5, item: 'wood', a: [2, 3], gx: 4 },
};
const xpNeed = lv => Math.floor(30 * Math.pow(lv, 1.6));
const gxpNeed = lv => Math.floor(20 * Math.pow(lv, 1.5));
const MAXLV = 30;

/* ---------------- 자원 노드 / 상자 / 시설 ---------------- */
const nodes = [];
for (let y = 3; y < H - 3; y++) for (let x = 3; x < W - 3; x++) {
  const i = y * W + x, t = tiles[i], b = biome[i];
  if (BLOCK.has(t) || t === ROAD || t === BRIDGE || t === STONE || b === TOWN) continue;
  if (Math.hypot(x - CX, y - CY) < TOWN_R + 2) continue;
  const r = R(), d = Math.hypot((x - CX) / CX, (y - CY) / CY);
  let type = null;
  if (t === GRASS) type = r < .03 ? 'tree' : r < .042 ? 'rock' : r < .064 ? 'herb' : null;
  else if (t === FOREST) type = r < .12 ? 'tree' : r < .15 ? 'herb' : r < .16 ? 'rock' : null;
  else if (t === SAND) type = r < .02 ? 'rock' : r < .03 ? 'gold' : null;
  else if (t === SNOW) type = r < .022 ? 'crystal' : r < .04 ? 'rock' : r < .07 ? 'pine' : null;
  else if (t === SWAMP) type = r < .045 ? 'herb' : r < .085 ? 'tree' : null;
  else if (t === ASH) type = r < .03 ? 'rock' : r < .045 ? 'gold' : r < .065 ? 'ore' : null;
  if (type === 'rock' && R() < .12 + d * .4) type = 'ore';
  if (type) nodes.push({ id: nodes.length, k: type, x: x * TS + 8, y: y * TS + 12, hp: NODES[type].hp, alive: true, back: 0 });
}
const chests = [];
for (let tries = 0; chests.length < 55 && tries < 5000; tries++) {
  const x = 4 + Math.floor(R() * (W - 8)), y = 4 + Math.floor(R() * (H - 8)), i = y * W + x;
  if (BLOCK.has(tiles[i]) || biome[i] === TOWN || Math.hypot(x - CX, y - CY) < TOWN_R + 6) continue;
  if (chests.some(c => Math.abs(c.x / TS - x) < 8 && Math.abs(c.y / TS - y) < 8)) continue;
  const d = Math.hypot((x - CX) / CX, (y - CY) / CY);
  const tier = biome[i] === VOLC ? 4 : Math.max(1, Math.min(4, 1 + Math.floor((d - .2) * 4.2)));
  chests.push({ id: chests.length, x: x * TS + 8, y: y * TS + 10, tier });
}
const ST = {
  fountain: { k: 'fountain', n: '치유의 샘', x: CX * TS, y: CY * TS + 3 * TS },
  board: { k: 'board', n: '모험가 길드 게시판', x: (CX - 5) * TS, y: (CY - 4) * TS },
  forge: { k: 'forge', n: '대장간', x: (CX + 5) * TS, y: (CY - 4) * TS },
  shop: { k: 'shop', n: '잡화 상인', x: (CX - 5) * TS, y: (CY + 4) * TS + 8 },
};
const SPAWN = { x: CX * TS + 24, y: (CY + 1) * TS + 8 };
// 보스 둥지: 화산에서 가장 먼 걸을 수 있는 지점
let bossHome = null;
{ let best = -1; for (let y = 4; y < H - 4; y++) for (let x = 4; x < W - 4; x++) { const i = y * W + x; if (biome[i] !== VOLC || BLOCK.has(tiles[i])) continue; let ok = true; for (let dy = -2; dy <= 2 && ok; dy++) for (let dx = -2; dx <= 2; dx++) if (BLOCK.has(tiles[(y + dy) * W + x + dx])) { ok = false; break; } if (!ok) continue; const d = Math.hypot(x - CX, y - CY); if (d > best) { best = d; bossHome = { x: x * TS + 8, y: y * TS + 8 }; } } }

/* ---------------- 상태 ---------------- */
let NID = 1;
const players = new Map(), monsters = new Map(), projs = new Map();
const regionPop = new Array(TOWN_RID + 1).fill(0);
let bossId = 0, bossRespawn = Date.now() + 60_000, fxAll = [];
const T0 = Date.now(), DAY = 600_000;

/* ---------------- 유틸 ---------------- */
const send = (p, o) => { if (p.ws.readyState === 1) p.ws.send(JSON.stringify(o)); };
const note = (p, m, c) => send(p, { t: 'note', m, c: c || '#fff' });
const broadcast = o => { const s = JSON.stringify(o); for (const p of players.values()) if (p.ws.readyState === 1) p.ws.send(s); };
function fx(o) { fxAll.push(o); }
function addItem(p, id, n = 1, silent) { if (!ITEMS[id] || n <= 0) return; p.inv[id] = (p.inv[id] || 0) + n; p.dirty = p.saveDirty = true; if (!silent) send(p, { t: 'loot', x: p.x, y: p.y - 18, s: `+${n} ${ITEMS[id].n}`, c: ITEMS[id].c }); }
function takeItem(p, id, n = 1) { if ((p.inv[id] || 0) < n) return false; p.inv[id] -= n; if (p.inv[id] <= 0) delete p.inv[id]; p.dirty = p.saveDirty = true; return true; }
function stats(p) {
  let atk = 6 + (p.lv - 1) * 3, def = Math.floor((p.lv - 1) * .8), mhp = 100 + (p.lv - 1) * 18;
  for (const s of ['weapon', 'armor', 'acc']) { const it = ITEMS[p.equip[s]]; if (!it) continue; atk += it.atk || 0; def += it.def || 0; mhp += it.hp || 0; }
  p.atk = atk; p.def = def; p.mhp = mhp; if (p.hp > mhp) p.hp = mhp;
}
function giveXp(p, n) {
  if (p.lv >= MAXLV) return; p.xp += Math.round(n); p.dirty = p.saveDirty = true;
  while (p.lv < MAXLV && p.xp >= xpNeed(p.lv)) { p.xp -= xpNeed(p.lv); p.lv++; stats(p); p.hp = p.mhp; fx({ k: 'lv', x: p.x, y: p.y, id: p.id }); note(p, `레벨 업! Lv.${p.lv}`, '#ffd24a'); if (p.lv % 5 === 0) broadcast({ t: 'chat', n: '📢', m: `${p.name}님이 Lv.${p.lv}에 도달했습니다!`, sys: 1 }); }
}
function giveGxp(p, n) { p.gxp += n; while (p.gxp >= gxpNeed(p.glv)) { p.gxp -= gxpNeed(p.glv); p.glv++; note(p, `채집 숙련도 상승! 채집 Lv.${p.glv}`, '#8ef08e'); } }
function dmgCalc(atk, def) { let d = atk * rnd(.85, 1.15) - def * .5; const crit = Math.random() < .1; if (crit) d *= 1.8; return { v: Math.max(1, Math.round(d)), crit }; }

/* ---------------- 퀘스트 ---------------- */
function genQuest(p) {
  const lv = p.lv, q = { id: NID++, have: 0 };
  const mons = BMON.filter(k => MON[k].base <= lv + 2);
  const mats = ['wood', 'stone', 'herb'].concat(lv >= 3 ? ['iron', 'gel', 'hide'] : ['gel']).concat(lv >= 6 ? ['stinger', 'gold_ore'] : []).concat(lv >= 9 ? ['crystal', 'moss'] : []).concat(lv >= 14 ? ['ember'] : []);
  const undis = regions.filter(r => !p.disc.has(r.id) && r.b !== TOWN && [1, 3, 6, 9, 9, 14][r.b] <= lv + 4);
  const r = Math.random();
  if (r < .34 || (r >= .74 && r < .86 && !undis.length)) { const k = pick(mons.slice(-3)); q.type = 'kill'; q.tg = k; q.need = ri(5, 10); q.title = `${MON[k].n} ${q.need}마리 처치`; }
  else if (r < .6) { const m = pick(mats.slice(-5)); q.type = 'gather'; q.tg = m; q.need = ri(6, 12); q.title = `${ITEMS[m].n} ${q.need}개 모으기`; }
  else if (r < .74) { q.type = 'elite'; q.need = lv >= 8 ? ri(1, 2) : 1; q.title = `정예 몬스터 ${q.need}마리 처치`; }
  else if (r < .86) { const g = pick(undis); q.type = 'explore'; q.tg = g.id; q.need = 1; q.title = `'${g.n}' 탐험하기`; }
  else if (r < .94 && lv >= 5) { q.type = 'pvp'; q.need = 1; q.title = `현상금 사냥: PVP 승리 1회`; }
  else if (lv >= 17) { q.type = 'boss'; q.need = 1; q.title = `고대 화염룡 토벌`; }
  else { const k = pick(mons.slice(-2)); q.type = 'kill'; q.tg = k; q.need = ri(6, 12); q.title = `${MON[k].n} ${q.need}마리 처치`; }
  const mult = { kill: .3, gather: .28, elite: .45, explore: .35, pvp: .5, boss: 1.6 }[q.type];
  q.xp = Math.round(xpNeed(lv) * mult); q.gold = Math.round((12 + lv * 9) * (mult / .3) * rnd(.9, 1.2));
  if (Math.random() < .35) q.item = lv >= 10 ? 'hipotion' : 'potion';
  return q;
}
function questEvent(p, type, tg, n = 1) {
  for (const q of p.quests.slice()) {
    if (q.type !== type) continue; if (q.tg !== undefined && q.tg !== tg) continue;
    q.have = Math.min(q.need, q.have + n); p.dirty = p.saveDirty = true;
    if (q.have >= q.need) {
      p.quests.splice(p.quests.indexOf(q), 1);
      giveXp(p, q.xp); p.gold += q.gold; if (q.item) addItem(p, q.item, 2, true);
      note(p, `퀘스트 완료: ${q.title}  (+${q.xp} XP, +${q.gold} G${q.item ? ', ' + ITEMS[q.item].n + ' x2' : ''})`, '#7fffd4');
      while (p.offers.length < 4) p.offers.push(genQuest(p));
    }
  }
}

/* ---------------- 몬스터 ---------------- */
function makeMonster(type, x, y, lvl, elite) {
  const d = MON[type], f = 1 + .09 * (lvl - 1), fa = 1 + .08 * (lvl - 1);
  const m = { id: NID++, k: type, x, y, hx: x, hy: y, lvl, elite: 0, hp: 0, mhp: Math.round(d.hp * f), atk: d.atk * fa, def: d.def * (1 + .06 * (lvl - 1)), spd: d.spd, xp: d.xp * (1 + .12 * (lvl - 1)), f: 1, cd: 0, rcd: 0, tgt: 0, wx: x, wy: y, wt: 0, contrib: new Map(), ls: 0, rg: regionAt(x, y), boss: !!d.boss };
  if (elite) { const a = Math.floor(Math.random() * AFFIX.length), A = AFFIX[a]; m.elite = a + 1; m.mhp = Math.round(m.mhp * 3.2 * (A.hp || 1)); m.atk *= 1.5 * (A.atk || 1); m.def *= 1.3 * (A.def || 1); m.spd *= (A.spd || 1); m.ls = A.ls || 0; m.xp *= 5; }
  m.hp = m.mhp; monsters.set(m.id, m); regionPop[m.rg]++;
  return m;
}
function trySpawn(rid) {
  const cx = rid % RW, cy = Math.floor(rid / RW);
  for (let k = 0; k < 12; k++) {
    const tx = cx * RC + Math.floor(Math.random() * RC), ty = cy * RC + Math.floor(Math.random() * RC), i = ty * W + tx;
    if (BLOCK.has(tiles[i]) || biome[i] === TOWN || Math.hypot(tx - CX, ty - CY) < TOWN_R + 4) continue;
    const x = tx * TS + 8, y = ty * TS + 8;
    let near = false; for (const p of players.values()) if (Math.hypot(p.x - x, p.y - y) < 170) { near = true; break; }
    if (near) continue;
    const b = biome[i], type = BMON[b], d = normDist(x, y);
    const lvl = MON[type].base + Math.floor(d * 5) + (Math.random() < .3 ? 1 : 0);
    const el = Math.random() < .07;
    const m = makeMonster(type, x, y, lvl, el);
    return m;
  }
}
function monMove(m, dx, dy, dt, sp) {
  const L = Math.hypot(dx, dy); if (L < .01) return; const s = (sp || m.spd) * dt;
  const nx = m.x + dx / L * s, ny = m.y + dy / L * s;
  const ok = (x, y) => walk(x, y) && !inTown(x, y);
  if (ok(nx, m.y)) m.x = nx; if (ok(m.x, ny)) m.y = ny;
  if (Math.abs(dx) > .5) m.f = dx > 0 ? 1 : -1;
}
function killMonster(m, killer) {
  monsters.delete(m.id); regionPop[m.rg]--;
  fx({ k: 'die', x: m.x, y: m.y, b: m.boss ? 1 : 0 });
  const d = MON[m.k], now = Date.now();
  const contribs = [...m.contrib.entries()].filter(([id, t]) => now - t < 20000).map(([id]) => players.get(id)).filter(Boolean);
  if (killer && !contribs.includes(killer)) contribs.push(killer);
  for (const p of contribs) {
    let xp = m.xp; if (p.lv - m.lvl > 6) xp *= .2;
    giveXp(p, xp);
    const g = Math.round(rnd(d.g[0], d.g[1]) * (1 + .05 * m.lvl) * (m.elite ? 5 : 1)); p.gold += g;
    send(p, { t: 'loot', x: m.x, y: m.y - 22, s: `+${g} G`, c: '#ffd24a' });
    addItem(p, d.drop, m.boss ? ri(3, 5) : m.elite ? ri(3, 5) : (Math.random() < .75 ? ri(1, 2) : 0));
    if (Math.random() < (m.elite ? .5 : .07)) addItem(p, m.lvl >= 12 ? 'hipotion' : 'potion', 1);
    if (m.elite || m.boss) {
      const pool = Object.keys(ITEMS).filter(k => ['weapon', 'armor', 'acc'].includes(ITEMS[k].t) && ITEMS[k].lv <= m.lvl + 3 && ITEMS[k].lv >= m.lvl - 8);
      if (pool.length && Math.random() < (m.boss ? 1 : .35)) { const it = pick(pool); addItem(p, it, 1); note(p, `${m.boss ? '보스' : '정예'} 전리품: ${ITEMS[it].n}!`, '#ffb02a'); }
      if (m.boss) addItem(p, 'elixir', 2);
    }
    questEvent(p, 'kill', m.k); if (m.elite) questEvent(p, 'elite'); if (m.boss) questEvent(p, 'boss');
    p.dirty = true;
  }
  if (m.boss) { bossId = 0; bossRespawn = now + 6 * 60_000; broadcast({ t: 'chat', n: '📢', m: `${contribs.map(p => p.name).join(', ')} 님이 고대 화염룡을 쓰러뜨렸습니다!`, sys: 1 }); }
  else if (m.elite && killer) broadcast({ t: 'chat', n: '⚔', m: `${killer.name}님이 정예 [${AFFIX[m.elite - 1].n} ${d.n}]을(를) 처치했습니다.`, sys: 1 });
}
function hitMonster(m, p, atk) {
  const r = dmgCalc(atk, m.def); m.hp -= r.v; m.contrib.set(p.id, Date.now());
  if (!m.tgt || Math.random() < .3) m.tgt = p.id;
  p.lastCombat = Date.now();
  fx({ k: 'dmg', x: m.x, y: m.y - 10, v: r.v, cr: r.crit ? 1 : 0, c: 'm', id: m.id });
  if (m.hp <= 0) killMonster(m, p);
}

/* ---------------- 플레이어 피해 / PVP ---------------- */
function canPvp(a, b) {
  if (a === b || a.dead || b.dead) return false;
  if (inTown(a.x, a.y) || inTown(b.x, b.y)) return false;
  if (biomeAt(a.x, a.y) === VOLC && biomeAt(b.x, b.y) === VOLC) return true;
  return a.pvp && b.pvp;
}
function hurtPlayer(p, atk, src) {
  if (p.dead || inTown(p.x, p.y)) return;
  const r = dmgCalc(atk, p.def); p.hp -= r.v; p.lastCombat = Date.now(); p.dirty = true;
  fx({ k: 'dmg', x: p.x, y: p.y - 16, v: r.v, cr: r.crit ? 1 : 0, c: 'p', id: p.id });
  if (src && src.ls) { src.hp = Math.min(src.mhp, src.hp + r.v * src.ls); }
  if (src && src.isP) src.lastCombat = Date.now();
  if (p.hp <= 0) killPlayer(p, src);
}
function killPlayer(p, src) {
  p.hp = 0; p.dead = true; p.respawnAt = Date.now() + 4000; p.deaths++; p.dirty = p.saveDirty = true;
  const lost = Math.floor(p.gold * .1); p.gold -= lost;
  fx({ k: 'die', x: p.x, y: p.y, b: 0 });
  if (src && src.isP) {
    src.gold += lost; src.kills++; src.dirty = src.saveDirty = true;
    giveXp(src, 20 + p.lv * 10);
    note(src, `${p.name}님을 쓰러뜨렸습니다! (+${lost} G)`, '#ff6a6a'); questEvent(src, 'pvp');
    send(p, { t: 'dead', by: src.name, lost });
    broadcast({ t: 'chat', n: '☠', m: `${src.name}님이 ${p.name}님을 쓰러뜨렸습니다.`, sys: 1 });
  } else send(p, { t: 'dead', by: src ? (src.nm || '몬스터') : '알 수 없음', lost });
}

/* ---------------- 공격 ---------------- */
function playerAttack(p, ang) {
  const now = Date.now(); const w = ITEMS[p.equip.weapon];
  const bow = w && w.bow; const cd = bow ? 520 : 360;
  if (now - p.lastAtk < cd || p.dead) return; p.lastAtk = now; p.aim = ang;
  fx({ k: 'sw', id: p.id, a: +ang.toFixed(2), bow: bow ? 1 : 0 });
  if (bow) {
    const id = NID++; projs.set(id, { id, k: 'arrow', x: p.x + Math.cos(ang) * 8, y: p.y - 6 + Math.sin(ang) * 8, vx: Math.cos(ang) * 300, vy: Math.sin(ang) * 300, life: 1.05, atk: p.atk, own: p.id, op: 1 });
    return;
  }
  const reach = 30, ca = Math.cos(ang), sa = Math.sin(ang), cx = p.x, cy = p.y - 6;
  const inArc = (x, y, extra) => { const dx = x - cx, dy = y - cy, L = Math.hypot(dx, dy); if (L > reach + extra) return false; if (L < 8) return true; return (dx * ca + dy * sa) / L > .42; };
  let hitAny = false;
  for (const m of monsters.values()) { if (inArc(m.x, m.y - 4, m.boss ? 22 : 8)) { hitMonster(m, p, p.atk); hitAny = true; } }
  for (const o of players.values()) { if (o !== p && canPvp(p, o) && inArc(o.x, o.y - 6, 6)) { hurtPlayer(o, p.atk * .8, p); hitAny = true; } }
  if (!hitAny) { // 채집
    let best = null, bd = 1e9;
    for (const n of nearNodes(cx, cy)) { if (!n.alive) continue; const dd = Math.hypot(n.x - cx, n.y - 6 - cy); if (dd < reach + 4 && dd < bd && inArc(n.x, n.y - 6, 6)) { bd = dd; best = n; } }
    if (best) gatherHit(p, best);
  }
}
function gatherHit(p, n) {
  n.hp--; fx({ k: 'gat', x: n.x, y: n.y - 6, id: n.id });
  if (n.hp > 0) return;
  const d = NODES[n.k]; n.alive = false; n.back = Date.now() + rnd(40000, 65000);
  broadcast({ t: 'nd', id: n.id, a: 0 });
  let amt = ri(d.a[0], d.a[1]); if (Math.random() < p.glv * .05) amt++;
  addItem(p, d.item, amt); questEvent(p, 'gather', d.item, amt);
  if (d.extra && Math.random() < .6) { addItem(p, d.extra, 1); questEvent(p, 'gather', d.extra, 1); }
  if (n.k === 'herb' && Math.random() < .1) addItem(p, 'gel', 1);
  giveGxp(p, d.gx); giveXp(p, d.gx * .6);
}
// 노드 공간 해시
const NG = 4, nodeGrid = new Map();
for (const n of nodes) { const k = (Math.floor(n.x / TS / NG)) + ',' + (Math.floor(n.y / TS / NG)); if (!nodeGrid.has(k)) nodeGrid.set(k, []); nodeGrid.get(k).push(n); }
function* nearNodes(x, y) { const gx = Math.floor(x / TS / NG), gy = Math.floor(y / TS / NG); for (let a = -1; a <= 1; a++) for (let b = -1; b <= 1; b++) { const l = nodeGrid.get((gx + a) + ',' + (gy + b)); if (l) yield* l; } }

/* ---------------- 저장 (서명된 세이브) ---------------- */
const sign = b => crypto.createHmac('sha256', SECRET).update(b).digest('hex');
function makeSave(p) {
  const o = { v: 1, sid: p.sid, name: p.name, hair: p.hair, shirt: p.shirt, lv: p.lv, xp: p.xp, glv: p.glv, gxp: p.gxp, gold: p.gold, inv: p.inv, equip: p.equip, quests: p.quests, offers: p.offers, disc: [...p.disc], kills: p.kills, deaths: p.deaths, ts: Date.now() };
  const b = Buffer.from(JSON.stringify(o)).toString('base64'); return { b, s: sign(b) };
}
function loadSave(sv) {
  try {
    if (!sv || typeof sv.b !== 'string' || typeof sv.s !== 'string' || sv.b.length > 200000) return null;
    const exp = sign(sv.b); if (exp.length !== sv.s.length || !crypto.timingSafeEqual(Buffer.from(exp), Buffer.from(sv.s))) return null;
    return JSON.parse(Buffer.from(sv.b, 'base64').toString());
  } catch { return null; }
}

/* ---------------- 접속 ---------------- */
const wss = new WebSocketServer({ server, maxPayload: 256 * 1024 });
const tileStr = Array.from(tiles, t => String.fromCharCode(48 + t)).join('');
const biomeStr = Array.from(biome, t => String.fromCharCode(48 + t)).join('');
const cleanColor = c => /^#[0-9a-fA-F]{6}$/.test(c || '') ? c : null;

wss.on('connection', ws => {
  let p = null; let msgs = 0, msgT = Date.now();
  ws.on('message', raw => {
    const now = Date.now(); if (now - msgT > 1000) { msgT = now; msgs = 0; } if (++msgs > 80) return;
    let m; try { m = JSON.parse(raw); } catch { return; }
    if (!m || typeof m.t !== 'string') return;
    if (!p) { if (m.t === 'join') p = join(ws, m); return; }
    handle(p, m);
  });
  ws.on('close', () => { if (p) { players.delete(p.id); broadcast({ t: 'chat', n: '📢', m: `${p.name}님이 떠났습니다.`, sys: 1 }); } });
  ws.on('error', () => { });
});

function join(ws, m) {
  const sv = loadSave(m.save);
  let name = String((sv && sv.name) || m.name || '').replace(/[<>&"'`\\]/g, '').trim().slice(0, 12);
  if (!name) name = '모험가' + Math.floor(Math.random() * 999);
  for (const o of players.values()) if (o.name === name) { ws.send(JSON.stringify({ t: 'err', m: '이미 접속 중인 이름이에요. 다른 이름을 써 주세요.' })); return null; }
  const p = {
    id: NID++, ws, isP: 1, name, sid: (sv && sv.sid) || crypto.randomBytes(8).toString('hex'),
    hair: cleanColor(sv ? sv.hair : m.hair) || '#5a3a22', shirt: cleanColor(sv ? sv.shirt : m.shirt) || '#3a7bd5',
    x: SPAWN.x + rnd(-10, 10), y: SPAWN.y + rnd(-6, 6), f: 1, aim: 0, mv: 0,
    lv: 1, xp: 0, glv: 1, gxp: 0, gold: 30, inv: { potion: 3 }, equip: { weapon: 'wsword', armor: null, acc: null },
    quests: [], offers: [], disc: new Set([TOWN_RID]), kills: 0, deaths: 0,
    hp: 100, mhp: 100, atk: 1, def: 0, pvp: false, lastCombat: 0, lastAtk: 0, lastPot: 0, lastDash: 0, mb: 200, chestCd: {},
    dead: false, respawnAt: 0, dirty: true, saveDirty: true, region: TOWN_RID, lastChat: 0,
  };
  if (sv) {
    const num = (v, d, lo, hi) => Number.isFinite(v) ? Math.max(lo, Math.min(hi, v)) : d;
    p.lv = num(sv.lv, 1, 1, MAXLV); p.xp = num(sv.xp, 0, 0, 1e9); p.glv = num(sv.glv, 1, 1, 999); p.gxp = num(sv.gxp, 0, 0, 1e9); p.gold = num(sv.gold, 0, 0, 1e9);
    p.inv = {}; for (const k in (sv.inv || {})) if (ITEMS[k]) p.inv[k] = num(sv.inv[k], 0, 0, 99999);
    for (const s of ['weapon', 'armor', 'acc']) { const it = sv.equip && sv.equip[s]; p.equip[s] = it && ITEMS[it] && ITEMS[it].t === s ? it : null; }
    if (Array.isArray(sv.quests)) p.quests = sv.quests.slice(0, 3); if (Array.isArray(sv.offers)) p.offers = sv.offers.slice(0, 4);
    if (Array.isArray(sv.disc)) for (const r of sv.disc) if (regions[r]) p.disc.add(r);
    p.kills = num(sv.kills, 0, 0, 1e9); p.deaths = num(sv.deaths, 0, 0, 1e9);
  }
  while (p.offers.length < 4) p.offers.push(genQuest(p));
  stats(p); p.hp = p.mhp;
  players.set(p.id, p);
  const now = Date.now();
  ws.send(JSON.stringify({
    t: 'welcome', id: p.id, x: p.x, y: p.y, W, H, TS, CX, CY, TOWN_R, RC, RW, RH, TOWN_RID,
    tiles: tileStr, biome: biomeStr, regions, biomeName: BIOME_NAME,
    nodes: nodes.map(n => [n.id, n.k, n.x, n.y, n.alive ? 1 : 0]), chests: chests.map(c => [c.id, c.x, c.y, c.tier]),
    st: Object.values(ST), items: ITEMS, recipes: RECIPES, shop: SHOP, mons: Object.fromEntries(Object.entries(MON).map(([k, v]) => [k, { n: v.n, boss: v.boss || 0 }])), affix: AFFIX.map(a => a.n), nodeNames: Object.fromEntries(Object.entries(NODES).map(([k, v]) => [k, v.n])),
    boss: bossHome, tm: ((now - T0) % DAY) / DAY,
  }));
  send(p, { t: 'save', ...makeSave(p) }); p.saveDirty = false;
  broadcast({ t: 'chat', n: '📢', m: `${p.name}님이 접속했습니다. (Lv.${p.lv})`, sys: 1 });
  return p;
}

function nearSt(p, k, r = 48) { const s = ST[k]; return Math.hypot(p.x - s.x, p.y - s.y) < r; }

function handle(p, m) {
  const now = Date.now();
  switch (m.t) {
    case 'mv': {
      if (p.dead) return;
      const nx = +m.x, ny = +m.y; if (!Number.isFinite(nx) || !Number.isFinite(ny)) return;
      const dx = nx - p.x, dy = ny - p.y, dist = Math.hypot(dx, dy);
      let tx = nx, ty = ny, corr = false;
      if (dist > p.mb) { tx = p.x + dx / dist * p.mb; ty = p.y + dy / dist * p.mb; corr = true; }
      if (walk(tx, ty)) { p.mb -= Math.min(dist, p.mb); p.x = tx; p.y = ty; } else corr = true;
      if (corr) send(p, { t: 'pos', x: p.x, y: p.y });
      if (Number.isFinite(+m.a)) p.aim = +m.a; p.f = m.f === -1 ? -1 : 1; p.mv = m.w ? 1 : 0;
      const rg = regionAt(p.x, p.y);
      if (rg !== p.region) { p.region = rg; if (!p.disc.has(rg)) { p.disc.add(rg); const xp = 20 + p.lv * 8; giveXp(p, xp); p.gold += 10 + p.lv * 2; note(p, `새로운 지역 발견! 「${regions[rg].n}」 (+${xp} XP)`, '#9fd8ff'); questEvent(p, 'explore', rg); p.dirty = p.saveDirty = true; } }
      return;
    }
    case 'dash': if (now - p.lastDash > 1100 && !p.dead) { p.lastDash = now; p.mb += 120; } return;
    case 'atk': if (Number.isFinite(+m.a)) playerAttack(p, +m.a); return;
    case 'pvp': {
      if (!p.pvp) { p.pvp = true; note(p, 'PVP 모드 ON — 다른 PVP 플레이어를 공격할 수 있어요 (마을 제외)', '#ff6a6a'); }
      else if (now - p.lastCombat < 8000) note(p, '전투 중에는 PVP를 끌 수 없어요 (8초 대기)', '#ffaaaa');
      else { p.pvp = false; note(p, 'PVP 모드 OFF', '#aaffaa'); }
      p.dirty = true; return;
    }
    case 'use': {
      const it = ITEMS[m.i]; if (!it || it.t !== 'use' || p.dead) return;
      if (now - p.lastPot < 900) return; if (!takeItem(p, m.i)) return note(p, '물약이 없어요', '#faa');
      p.lastPot = now; const h = Math.min(p.mhp - p.hp, it.heal); p.hp += h; fx({ k: 'dmg', x: p.x, y: p.y - 16, v: Math.round(h), c: 'h', id: p.id }); p.dirty = true; return;
    }
    case 'equip': {
      const it = ITEMS[m.i]; if (!it || !['weapon', 'armor', 'acc'].includes(it.t)) return;
      if (p.lv < it.lv) return note(p, `레벨 ${it.lv} 이상 장착 가능`, '#faa');
      if (!takeItem(p, m.i)) return; if (p.equip[it.t]) addItem(p, p.equip[it.t], 1, true); p.equip[it.t] = m.i; stats(p); p.dirty = p.saveDirty = true; return;
    }
    case 'unequip': { const s = m.s; if (!['weapon', 'armor', 'acc'].includes(s) || !p.equip[s]) return; addItem(p, p.equip[s], 1, true); p.equip[s] = null; stats(p); p.dirty = true; return; }
    case 'craft': {
      const r = RECIPES[m.r | 0]; if (!r) return; if (!nearSt(p, 'forge', 64)) return note(p, '대장간 근처에서만 제작할 수 있어요', '#faa');
      for (const k in r.need) if ((p.inv[k] || 0) < r.need[k]) return note(p, '재료가 부족해요', '#faa');
      for (const k in r.need) takeItem(p, k, r.need[k]); addItem(p, r.o, r.k || 1, true); note(p, `제작 완료: ${ITEMS[r.o].n}${r.k ? ' x' + r.k : ''}`, '#ffd24a'); fx({ k: 'craft', x: ST.forge.x, y: ST.forge.y - 10 }); giveXp(p, 3 + (ITEMS[r.o].lv || 1)); return;
    }
    case 'buy': { const price = SHOP[m.i]; const n = Math.max(1, Math.min(20, m.n | 0)); if (!price || !nearSt(p, 'shop', 64)) return; if (p.gold < price * n) return note(p, '골드가 부족해요', '#faa'); p.gold -= price * n; addItem(p, m.i, n, true); note(p, `${ITEMS[m.i].n} x${n} 구매`, '#ffd24a'); return; }
    case 'sell': { const it = ITEMS[m.i]; const n = Math.max(1, m.n | 0); if (!it || !nearSt(p, 'shop', 64)) return; const have = p.inv[m.i] || 0; const k = Math.min(have, n); if (!k) return; takeItem(p, m.i, k); p.gold += it.v * k; note(p, `${it.n} x${k} 판매 (+${it.v * k} G)`, '#ffd24a'); return; }
    case 'accept': {
      if (!nearSt(p, 'board', 64)) return note(p, '길드 게시판 앞에서 받을 수 있어요', '#faa');
      if (p.quests.length >= 3) return note(p, '퀘스트는 최대 3개까지 진행할 수 있어요', '#faa');
      const i = p.offers.findIndex(q => q.id === m.q); if (i < 0) return; const q = p.offers.splice(i, 1)[0];
      if (q.type === 'explore' && p.disc.has(q.tg)) q.have = 0; p.quests.push(q); p.offers.push(genQuest(p)); p.dirty = p.saveDirty = true; note(p, `퀘스트 수락: ${q.title}`, '#7fffd4'); return;
    }
    case 'abandon': { const i = p.quests.findIndex(q => q.id === m.q); if (i >= 0) { p.quests.splice(i, 1); p.dirty = p.saveDirty = true; } return; }
    case 'reroll': { if (!nearSt(p, 'board', 64)) return; if (now - (p.lastReroll || 0) < 20000) return note(p, '20초 후에 다시 새로고침할 수 있어요', '#faa'); p.lastReroll = now; p.offers = [0, 0, 0, 0].map(() => genQuest(p)); p.dirty = true; return; }
    case 'open': {
      const c = chests[m.c | 0]; if (!c || p.dead) return; if (Math.hypot(c.x - p.x, c.y - p.y) > 34) return;
      if ((p.chestCd[c.id] || 0) > now) return note(p, '이미 열어본 상자예요. 나중에 다시 채워져요.', '#faa');
      p.chestCd[c.id] = now + 8 * 60_000;
      const g = Math.round(ri(15, 30) * c.tier * c.tier); p.gold += g; send(p, { t: 'loot', x: c.x, y: c.y - 20, s: `+${g} G`, c: '#ffd24a' });
      const mt = [[], ['wood', 'stone', 'herb', 'gel'], ['hide', 'iron', 'herb', 'gel'], ['crystal', 'moss', 'gold_ore', 'iron', 'stinger'], ['ember', 'gold_ore', 'crystal', 'moss']][c.tier];
      for (let i = 0; i < 2; i++) addItem(p, pick(mt), ri(2, 4));
      addItem(p, c.tier >= 3 ? 'hipotion' : 'potion', ri(1, 2));
      if (Math.random() < .3) { const pool = Object.keys(ITEMS).filter(k => ['weapon', 'armor', 'acc'].includes(ITEMS[k].t) && ITEMS[k].lv <= c.tier * 5 + 1 && ITEMS[k].lv >= c.tier * 5 - 6); if (pool.length) { const it = pick(pool); addItem(p, it, 1); note(p, `보물상자에서 ${ITEMS[it].n} 발견!`, '#ffb02a'); } }
      giveXp(p, 10 * c.tier * c.tier); fx({ k: 'chest', x: c.x, y: c.y, id: c.id }); p.dirty = p.saveDirty = true; return;
    }
    case 'chat': {
      const s = String(m.m || '').replace(/[<>]/g, '').trim().slice(0, 100); if (!s || now - p.lastChat < 700) return; p.lastChat = now;
      broadcast({ t: 'chat', n: p.name, m: s, id: p.id, pvp: p.pvp ? 1 : 0 }); return;
    }
  }
}

/* ---------------- 게임 루프 ---------------- */
let last = Date.now(), tickN = 0;
setInterval(() => {
  const now = Date.now(), dt = Math.min(.1, (now - last) / 1000); last = now; tickN++;

  // 플레이어
  for (const p of players.values()) {
    p.mb = Math.min(260, p.mb + SPEED * 1.55 * dt);
    if (p.dead) { if (now >= p.respawnAt) { p.dead = false; p.hp = p.mhp; p.x = SPAWN.x + rnd(-12, 12); p.y = SPAWN.y; p.mb = 200; send(p, { t: 'pos', x: p.x, y: p.y, rs: 1 }); p.dirty = true; } continue; }
    if (p.hp < p.mhp) {
      let reg = 0; if (now - p.lastCombat > 6000) reg += p.mhp * .02 * dt; if (Math.hypot(p.x - ST.fountain.x, p.y - ST.fountain.y) < 48) reg += p.mhp * .2 * dt;
      if (reg) { p.hp = Math.min(p.mhp, p.hp + reg); if (tickN % 5 === 0) p.dirty = true; }
    }
  }

  // 자원 리스폰
  if (tickN % 10 === 0) for (const n of nodes) if (!n.alive && now > n.back) { n.alive = true; n.hp = NODES[n.k].hp; broadcast({ t: 'nd', id: n.id, a: 1 }); }

  // 몬스터 스폰
  if (tickN % 20 === 0) for (let r = 0; r < TOWN_RID; r++) { const cap = regions[r].b === VOLC ? 5 : 6; if (regionPop[r] < cap) trySpawn(r); }
  if (!bossId && bossHome && now > bossRespawn) { const b = makeMonster('dragon', bossHome.x, bossHome.y, 24, false); bossId = b.id; broadcast({ t: 'chat', n: '🐉', m: `고대 화염룡이 화산 깊은 곳 「${regions[regionAt(b.x, b.y)].n}」에서 깨어났습니다! (무법지대)`, sys: 1 }); }

  // 몬스터 AI
  const plist = [...players.values()].filter(p => !p.dead);
  for (const m of monsters.values()) {
    let nearest = null, nd = 1e9;
    for (const p of plist) { const d = Math.hypot(p.x - m.x, p.y - m.y); if (d < nd) { nd = d; nearest = p; } }
    if (nd > 700) { m.tgt = 0; if (m.hp < m.mhp) m.hp = Math.min(m.mhp, m.hp + m.mhp * .1 * dt); continue; }
    const D = MON[m.k];
    let tgt = m.tgt ? players.get(m.tgt) : null;
    const homeD = Math.hypot(m.x - m.hx, m.y - m.hy);
    if (tgt && (tgt.dead || inTown(tgt.x, tgt.y) || Math.hypot(tgt.x - m.x, tgt.y - m.y) > D.ag * 2.4 || homeD > (m.boss ? 260 : 380))) { tgt = null; m.tgt = 0; m.ret = 1; }
    if (!tgt && !m.ret && nearest && nd < D.ag * (m.elite ? 1.2 : 1) && !inTown(nearest.x, nearest.y)) { tgt = nearest; m.tgt = nearest.id; }
    m.cd -= dt; m.rcd -= dt;
    if (tgt) {
      const dx = tgt.x - m.x, dy = (tgt.y - 4) - m.y, d = Math.hypot(dx, dy);
      const reach = m.boss ? 40 : 18;
      if (D.rng && d > 50 && d < (m.boss ? 260 : 190)) {
        if (m.rcd <= 0) {
          m.rcd = m.boss ? 1.6 : (m.elite ? 1.4 : 2);
          const a = Math.atan2(dy, dx), spread = m.boss ? [-.3, -.15, 0, .15, .3] : m.elite ? [-.15, .15] : [0];
          for (const s of spread) { const id = NID++, sp = m.boss ? 170 : 150; projs.set(id, { id, k: D.rng, x: m.x, y: m.y - 6, vx: Math.cos(a + s) * sp, vy: Math.sin(a + s) * sp, life: 1.8, atk: m.atk * (m.boss ? .7 : .85), own: m.id, op: 0, src: m }); }
        }
        if (d > 120) monMove(m, dx, dy, dt, m.spd * .6); else if (Math.abs(dx) > .5) m.f = dx > 0 ? 1 : -1;
      } else if (d > reach) monMove(m, dx, dy, dt);
      else if (m.cd <= 0) { m.cd = m.elite ? .85 : 1.1; if (m.boss) m.cd = 1.3; fx({ k: 'bite', id: m.id }); hurtPlayer(tgt, m.atk, { nm: (m.elite ? AFFIX[m.elite - 1].n + ' ' : '') + D.n }); if (m.ls) m.hp = Math.min(m.mhp, m.hp + m.atk * m.ls); }
    } else if (m.ret) {
      monMove(m, m.hx - m.x, m.hy - m.y, dt, m.spd * 1.3); m.hp = Math.min(m.mhp, m.hp + m.mhp * .25 * dt);
      if (homeD < 12) { m.ret = 0; m.contrib.clear(); }
    } else {
      m.wt -= dt;
      if (m.wt <= 0) { m.wt = rnd(2, 5); m.wx = m.hx + rnd(-50, 50); m.wy = m.hy + rnd(-50, 50); }
      const dx = m.wx - m.x, dy = m.wy - m.y; if (Math.hypot(dx, dy) > 4) monMove(m, dx, dy, dt, m.spd * .35);
    }
  }

  // 투사체
  for (const pr of projs.values()) {
    pr.x += pr.vx * dt; pr.y += pr.vy * dt; pr.life -= dt;
    if (pr.life <= 0 || tileAt(pr.x, pr.y) === MOUNT) { projs.delete(pr.id); continue; }
    if (pr.op) {
      const owner = players.get(pr.own); if (!owner) { projs.delete(pr.id); continue; }
      let hit = false;
      for (const m of monsters.values()) if (Math.hypot(m.x - pr.x, m.y - 4 - pr.y) < (m.boss ? 26 : 10)) { hitMonster(m, owner, pr.atk); hit = true; break; }
      if (!hit) for (const o of players.values()) if (o !== owner && canPvp(owner, o) && Math.hypot(o.x - pr.x, o.y - 6 - pr.y) < 9) { hurtPlayer(o, pr.atk * .8, owner); hit = true; break; }
      if (hit) projs.delete(pr.id);
    } else {
      for (const o of plist) if (!o.dead && Math.hypot(o.x - pr.x, o.y - 6 - pr.y) < (pr.k === 'big' ? 12 : 9)) { const s = pr.src; hurtPlayer(o, pr.atk, { nm: s ? MON[s.k].n : '마법' }); projs.delete(pr.id); fx({ k: 'boom', x: pr.x, y: pr.y, kk: pr.k }); break; }
    }
  }

  // 스냅샷 전송
  const tm = ((now - T0) % DAY) / DAY;
  const fxs = fxAll; fxAll = [];
  for (const p of players.values()) {
    if (p.ws.readyState !== 1) continue;
    const vx = 460, vy = 320, inV = (x, y) => Math.abs(x - p.x) < vx && Math.abs(y - p.y) < vy;
    const P = [], M = [], J = [];
    for (const o of players.values()) if (o === p || inV(o.x, o.y)) P.push([o.id, o.name, Math.round(o.x), Math.round(o.y), Math.ceil(o.hp), o.mhp, o.lv, o.pvp ? 1 : 0, o.hair, o.shirt, o.equip.weapon || '', o.equip.armor || '', o.f, +o.aim.toFixed(2), o.dead ? 1 : 0, o.mv]);
    for (const m of monsters.values()) if (inV(m.x, m.y) || (m.boss && Math.abs(m.x - p.x) < 900 && Math.abs(m.y - p.y) < 700)) M.push([m.id, m.k, Math.round(m.x), Math.round(m.y), Math.ceil(m.hp), m.mhp, m.lvl, m.elite, m.f, m.tgt ? 1 : 0]);
    for (const pr of projs.values()) if (inV(pr.x, pr.y)) J.push([pr.id, pr.k, Math.round(pr.x), Math.round(pr.y), +Math.atan2(pr.vy, pr.vx).toFixed(2)]);
    const F = fxs.filter(f => f.x === undefined || inV(f.x, f.y) || f.id === p.id);
    const o = { t: 's', P, M, J, tm: +tm.toFixed(4) }; if (F.length) o.F = F;
    p.ws.send(JSON.stringify(o));
    if (p.dirty) {
      p.dirty = false;
      const cds = {}; for (const k in p.chestCd) if (p.chestCd[k] > now) cds[k] = p.chestCd[k] - now;
      send(p, { t: 'me', lv: p.lv, xp: p.xp, xn: xpNeed(p.lv), hp: Math.ceil(p.hp), mhp: p.mhp, atk: p.atk, def: p.def, gold: p.gold, glv: p.glv, gxp: p.gxp, gxn: gxpNeed(p.glv), inv: p.inv, equip: p.equip, quests: p.quests, offers: p.offers, disc: [...p.disc], kills: p.kills, deaths: p.deaths, pvp: p.pvp, cds, dead: p.dead });
    }
  }
  if (tickN % 60 === 0) for (const p of players.values()) if (p.saveDirty) { p.saveDirty = false; send(p, { t: 'save', ...makeSave(p) }); }
  if (tickN % 60 === 30) {
    const l = [...players.values()].sort((a, b) => b.lv - a.lv || b.xp - a.xp).slice(0, 8).map(p => [p.name, p.lv, p.kills, p.pvp ? 1 : 0]);
    broadcast({ t: 'lb', l, n: players.size });
  }
}, 50);

server.listen(PORT, () => console.log(`Pixel Realm Online — http://localhost:${PORT}  (nodes ${nodes.length}, chests ${chests.length}, boss ${bossHome ? 'ok' : 'none'})`));
