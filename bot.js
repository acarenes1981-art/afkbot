const mineflayer = require('mineflayer')
const http = require('http')
const fs = require('fs')
const crypto = require('crypto')
const cfg = require('./config.json')
const env = process.env
cfg.host = env.MC_HOST || cfg.host
cfg.port = Number(env.MC_PORT || cfg.port)
cfg.username = env.MC_USER || cfg.username
cfg.auth = env.MC_AUTH || cfg.auth
cfg.version = env.MC_VERSION || cfg.version
cfg.loginKomutu = env.MC_LOGIN || cfg.loginKomutu
const SIFRE = env.PANEL_SIFRE
if (!SIFRE || SIFRE.length < 8) { console.error('PANEL_SIFRE en az 8 karakter olmalı'); process.exit(1) }
const AUTH = 'Basic ' + Buffer.from('admin:' + SIFRE).toString('base64')

const KEYS = ['forward', 'back', 'left', 'right', 'jump', 'sneak', 'sprint']
const sessions = new Map(), clients = new Set()

const send = (res, type, data) => res.write(`data: ${JSON.stringify({ type, data })}\n\n`)
// Sunucudan gelen JSON/NBT yazıları düz metne çevirir
function txt (c) {
  if (c == null) return ''
  if (typeof c === 'number') return String(c)
  if (typeof c === 'string') {
    if (/^[[{"]/.test(c)) try { return txt(JSON.parse(c)) } catch {}
    return c.replace(/§./g, '')
  }
  if (Array.isArray(c)) return c.map(txt).join('')
  if (c.type && 'value' in c) return txt(c.type === 'list' ? c.value.value : c.value)
  return txt(c.text ?? c[''] ?? c.translate) + txt(c.with) + txt(c.extra)
}

const item = (it, slot) => it && ({
  slot, name: it.name, count: it.count,
  label: txt(it.customName) || it.displayName,
  lore: [].concat(it.customLore || []).map(txt).join('\n')
})

function createSession (name) {
let bot, timer, removed = false, online = false, antiAfk = true, autoRejoin = true
let wander = false, origin = null, goal = null, ticks = 0, last = null, stuck = 0
const tiles = new Map(), queue = new Set(), logs = []
const cast = (type, data) => clients.forEach(r => r.bot === name && send(r, type, data))
function log (msg) { logs.push(msg); if (logs.length > 100) logs.shift(); console.log(`[${name}] ${msg}`); cast('log', msg) }

function state () {
  if (!online || !bot.entity) return { online: false }
  const p = bot.entity.position, w = bot.currentWindow
  return {
    online: true, x: p.x, y: p.y, z: p.z, yaw: bot.entity.yaw,
    hp: bot.health, food: bot.food, hand: bot.quickBarSlot, antiAfk, autoRejoin, wander,
    inv: bot.inventory.slots.map(item).filter(Boolean),
    gui: w && { title: txt(w.title), size: w.slots.length, items: w.slots.map(item).filter(Boolean) },
    players: Object.values(bot.entities).filter(e => e.type === 'player' && e !== bot.entity)
      .map(e => ({ n: e.username, x: e.position.x, z: e.position.z }))
  }
}

// 2D harita: her chunk için en üstteki blokların adı
function scan (key) {
  const [cx, cz] = key.split(',').map(Number)
  const col = bot.world.getColumn(cx, cz)
  if (!col) return
  const min = bot.game.minY ?? 0
  let top = min + (bot.game.height ?? 256) - 1
  if (String(bot.game.dimension).includes('nether')) top = Math.floor(bot.entity.position.y) + 8
  const names = [], heights = []
  for (let z = 0; z < 16; z++) {
    for (let x = 0; x < 16; x++) {
      let name = 'air', y = top
      for (; y >= min; y--) {
        const b = bot.registry.blocksByStateId[col.getBlockStateId({ x, y, z })]
        if (b && !b.name.endsWith('air')) { name = b.name; break }
      }
      names.push(name); heights.push(y)
    }
  }
  const tile = { cx, cz, names, heights }
  tiles.set(key, tile); cast('tile', tile)
}

// Otomatik gezinme: başlangıç noktasının çevresinde rastgele yürür
function halt () {
  goal = null
  if (online) for (const k of ['forward', 'jump']) bot.setControlState(k, false)
}

// Bir adım ötede lav, su, ateş, kaktüs veya derin boşluk var mı
function danger (p, dx, dz) {
  for (let dy = 1; dy >= -3; dy--) {
    const b = bot.blockAt(p.offset(dx * 0.8, dy, dz * 0.8))
    if (!b || /lava|water|fire|cactus|magma|berry|powder_snow/.test(b.name)) return true
    if (dy < 0 && b.boundingBox === 'block') return false
  }
  return true
}

function walk () {
  if (!wander || !online || !bot.entity || bot.currentWindow) return
  const p = bot.entity.position
  if (!origin) origin = p.clone()
  if (p.distanceTo(origin) > 30) { wander = false; halt(); return log('Başlangıçtan uzaklaştı, gezinme kapatıldı') }
  if (!goal || ticks++ > 40 || stuck > 8 || Math.hypot(goal.x - p.x, goal.z - p.z) < 1) {
    const angle = Math.random() * 2 * Math.PI, r = Math.sqrt(Math.random()) * Number(env.YARICAP || 10)
    goal = { x: origin.x + Math.cos(angle) * r, z: origin.z + Math.sin(angle) * r }
    ticks = stuck = 0
  }
  const d = Math.hypot(goal.x - p.x, goal.z - p.z) || 1
  const dx = (goal.x - p.x) / d, dz = (goal.z - p.z) / d
  bot.look(Math.atan2(-dx, -dz), 0, true)
  if (danger(p, dx, dz)) return halt()
  stuck = last && p.distanceTo(last) < 0.1 ? stuck + 1 : 0
  last = p.clone()
  bot.setControlState('forward', true)
  bot.setControlState('jump', !!bot.entity.isCollidedHorizontally)
}

function connect () {
  bot = mineflayer.createBot({
    host: cfg.host, port: cfg.port, username: name,
    auth: name.includes('@') ? 'microsoft' : 'offline',
    onMsaCode: d => log(`Microsoft girişi: ${d.verification_uri} adresine git, kod: ${d.user_code}`),
    version: cfg.version, viewDistance: Number(env.GORUS || 12)
  })
  bot.once('spawn', () => {
    online = true; log('Sunucuya girildi')
    if (cfg.loginKomutu && !name.includes('@')) setTimeout(() => bot.chat(cfg.loginKomutu), 2000)
  })
  bot.on('message', m => log(m.toString()))
  bot._client.on('open_window', () => log('Sunucu menü gönderdi'))
  bot.on('resourcePack', () => bot.acceptResourcePack())
  bot.on('chunkColumnLoad', p => queue.add(`${p.x >> 4},${p.z >> 4}`))
  bot.on('chunkColumnUnload', p => {
    const k = `${p.x >> 4},${p.z >> 4}`; queue.delete(k); tiles.delete(k)
  })
  bot.on('blockUpdate', (_, b) => b && queue.add(`${b.position.x >> 4},${b.position.z >> 4}`))
  bot.on('respawn', () => { origin = goal = null; tiles.clear(); queue.clear(); cast('clear') })
  bot.on('windowOpen', w => log('Menü açıldı: ' + txt(w.title)))
  bot.on('kicked', r => log('Atıldın: ' + txt(r)))
  bot.on('error', e => log('Hata: ' + e.message))
  bot.on('end', sebep => {
    log('Sebep: ' + sebep)
    online = false; origin = goal = null; tiles.clear(); queue.clear(); cast('clear'); log('Bağlantı kesildi')
    if (autoRejoin && !removed) timer = setTimeout(connect, 15000)
  })
}

async function act ({ a, v, button = 0, mode = 0 }) {
  if (!online) return
  if (a === 'wander') { wander = !wander; origin = null; halt() }
  if (a === 'key' && v.down && wander) { wander = false; halt() }
  if (a === 'key' && KEYS.includes(v.k)) bot.setControlState(v.k, !!v.down)
  if (a === 'stop') bot.clearControlStates()
  if (a === 'chat') bot.chat(String(v))
  if (a === 'turn') await bot.look(bot.entity.yaw + v, 0, true)
  if (a === 'hand') bot.setQuickBarSlot(v)
  if (a === 'use') {
    // Eli sunucuyla yeniden eşitle: başka slota geçip geri dön
    const slot = bot.quickBarSlot
    bot.setQuickBarSlot((slot + 1) % 9); await bot.waitForTicks(3)
    bot.setQuickBarSlot(slot); await bot.waitForTicks(10)
    log('Sağ tık gönderildi: ' + (bot.heldItem ? txt(bot.heldItem.customName) || bot.heldItem.displayName : 'el boş'))
    bot.activateItem(); bot.swingArm()
  }
  if (a === 'hit') { const e = bot.entityAtCursor(4); e ? bot.attack(e) : bot.swingArm() }
  if (a === 'block') { const b = bot.blockAtCursor(4); if (b) await bot.activateBlock(b) }
  if (a === 'compass') {
    const c = bot.inventory.items().find(i => i.name === 'compass' || /selector|seçici/i.test(txt(i.customName)))
    if (!c) return log('Envanterde pusula veya oyun seçici yok')
    await bot.equip(c, 'hand'); await bot.waitForTicks(5); await act({ a: 'use' })
  }
  if (a === 'click') await bot.clickWindow(v, button, mode)
  if (a === 'close' && bot.currentWindow) bot.closeWindow(bot.currentWindow)
  if (a === 'drop' && bot.inventory.slots[v]) await bot.tossStack(bot.inventory.slots[v])
  if (a === 'antiAfk') antiAfk = !antiAfk
  if (a === 'autoRejoin') autoRejoin = !autoRejoin
}


const loops = [
  setInterval(walk, 250),
  setInterval(() => cast('state', state()), 500),
  setInterval(() => {
    if (!online || !bot.entity || ![...clients].some(r => r.bot === name)) return
    for (const k of [...queue].slice(0, 6)) { queue.delete(k); try { scan(k) } catch {} }
  }, 150),
  setInterval(() => {
    if (!online || !antiAfk || !bot.entity) return
    bot.swingArm()
    bot.setControlState('jump', true); setTimeout(() => bot.setControlState('jump', false), 300)
  }, 30000)
]
function remove () { removed = true; clearTimeout(timer); loops.forEach(clearInterval); bot.quit() }

connect()
return { act, remove, log, tiles, logs }
}

function add (name) {
  name = String(name).trim()
  if (!name || name.length > 64 || sessions.has(name) || sessions.size >= 5) return
  sessions.set(name, createSession(name))
  clients.forEach(r => send(r, 'bots', [...sessions.keys()]))
}

const server = () => ({ host: cfg.host, port: cfg.port, version: cfg.version || '' })

// Panelden sunucu değiştirir ve bütün botları yeni adrese bağlar
function setServer ({ host, version }) {
  const match = /^([A-Za-z0-9._-]+)(?::(\d{1,5}))?$/.exec(String(host).trim())
  const port = Number(match?.[2] || 25565)
  if (!match || port < 1 || port > 65535) return
  cfg.host = match[1]; cfg.port = port
  cfg.version = String(version || '').trim() || false
  const names = [...sessions.keys()]
  sessions.forEach(s => s.remove()); sessions.clear()
  names.forEach(add)
  clients.forEach(r => send(r, 'server', server()))
}

async function handle (m) {
  if (m.a === 'add') return add(m.v)
  if (m.a === 'server') return setServer(m.v)
  const s = sessions.get(m.bot)
  if (!s) return
  if (m.a !== 'remove') return s.act(m).catch(e => s.log('Hata: ' + e.message))
  s.remove(); sessions.delete(m.bot)
  clients.forEach(r => send(r, 'bots', [...sessions.keys()]))
}

http.createServer((req, res) => {
  if (req.url === '/ping') return res.end('ok')
  const given = Buffer.from(req.headers.authorization || ''), want = Buffer.from(AUTH)
  if (given.length !== want.length || !crypto.timingSafeEqual(given, want)) {
    return setTimeout(() => res.writeHead(401, { 'WWW-Authenticate': 'Basic realm="panel", charset="UTF-8"' }).end(), 1000)
  }
  if (req.url.startsWith('/events')) {
    res.bot = new URL(req.url, 'http://x').searchParams.get('bot')
    res.writeHead(200, { 'Content-Type': 'text/event-stream' })
    clients.add(res); req.on('close', () => clients.delete(res))
    send(res, 'bots', [...sessions.keys()])
    send(res, 'server', server())
    const s = sessions.get(res.bot)
    if (s) { s.logs.forEach(l => send(res, 'log', l)); s.tiles.forEach(t => send(res, 'tile', t)) }
  } else if (req.method === 'POST' && req.headers['content-type'] === 'application/json') {
    let body = ''
    req.on('data', d => { body += d })
    req.on('end', async () => {
      try { await handle(JSON.parse(body)) } catch (e) { console.log('Hata: ' + e.message) }
      res.end()
    })
  } else {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8' })
    res.end(fs.readFileSync(__dirname + '/index.html'))
  }
}).listen(env.PORT || cfg.panelPort, '0.0.0.0', () => console.log('Panel hazır'))


String(cfg.username).split(',').forEach(add)

// Render uyumasın diye kendi dış adresine 5 dakikada bir istek atar
if (env.RENDER_EXTERNAL_URL) {
  setInterval(() => {
    fetch(env.RENDER_EXTERNAL_URL + '/ping').catch(e => console.log('Ping hatası: ' + e.message))
  }, 5 * 60 * 1000)
}
