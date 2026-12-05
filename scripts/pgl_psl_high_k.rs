// Ultra-fast O(1)-reset stamp BFS hunter over PSL(2, p) and PGL(2, p)
// Uses compact (p^3 + p^2) lookup table (<= 11 MB even at p = 139!)
// Hunts world-record (k, g)-graphs across g = 9, 10, 11, 12, 13, 14, 15, 16 and k = 4..20!
use std::collections::HashMap;
use std::fs::File;
use std::io::Write;
use std::sync::{Arc, Mutex};
use std::thread;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct Mat2 { a: u16, b: u16, c: u16, d: u16 }

struct CompactPGL {
    p: usize,
    inv: Vec<u16>,
    n_pgl: usize,
    n_psl: usize,
    elems: Vec<Mat2>,
    inv_elem: Vec<u32>,
    is_psl: Vec<bool>,
    code_to_id: Vec<u32>, // size p^3 + p^2
    id: u32,
    psl_invs: Vec<u32>,
    odd_invs: Vec<u32>,
    psl_pairs: Vec<(u32, u32)>,
    odd_pairs: Vec<(u32, u32)>,
}

impl CompactPGL {
    fn new(p: usize) -> Self {
        let mut inv = vec![0u16; p];
        for x in 1..p {
            let mut b = 1usize;
            let mut base = x;
            let mut exp = p - 2;
            while exp > 0 {
                if exp & 1 == 1 { b = (b * base) % p; }
                base = (base * base) % p;
                exp >>= 1;
            }
            inv[x] = b as u16;
        }
        let mut is_sq = vec![false; p];
        for x in 1..p { is_sq[(x * x) % p] = true; }

        let p2 = p * p;
        let p3 = p2 * p;
        let mut code_to_id = vec![u32::MAX; p3 + p2];
        let mut elems = Vec::with_capacity(p * (p * p - 1));
        let mut is_psl = Vec::with_capacity(p * (p * p - 1));

        // Type 1: a = 1, (b, c, d) in 0..p with d - b*c != 0 mod p
        for b in 0..p {
            for c in 0..p {
                let bc = (b * c) % p;
                for d in 0..p {
                    if d == bc { continue; }
                    let det = (d + p - bc) % p;
                    let idx = elems.len() as u32;
                    elems.push(Mat2 { a: 1, b: b as u16, c: c as u16, d: d as u16 });
                    is_psl.push(is_sq[det]);
                    code_to_id[(b * p + c) * p + d] = idx;
                }
            }
        }
        // Type 2: a = 0, b = 1, (c, d) in 0..p with c != 0 (det = -c mod p)
        for c in 1..p {
            let det = (p - c) % p;
            for d in 0..p {
                let idx = elems.len() as u32;
                elems.push(Mat2 { a: 0, b: 1, c: c as u16, d: d as u16 });
                is_psl.push(is_sq[det]);
                code_to_id[p3 + c * p + d] = idx;
            }
        }

        let n_pgl = elems.len();
        let n_psl = is_psl.iter().filter(|&&f| f).count();
        let id = code_to_id[1]; // a=1, b=0, c=0, d=1 -> (0*p + 0)*p + 1 = 1
        assert_eq!(elems[id as usize], Mat2 { a: 1, b: 0, c: 0, d: 1 });

        let mut s = Self {
            p, inv, n_pgl, n_psl, elems, inv_elem: vec![0; n_pgl], is_psl, code_to_id, id,
            psl_invs: Vec::new(), odd_invs: Vec::new(), psl_pairs: Vec::new(), odd_pairs: Vec::new(),
        };

        for u in 0..n_pgl {
            let m = s.elems[u];
            // inverse of [a b; c d] projectively is [d, -b; -c, a]
            let ia = m.d as usize;
            let ib = (p - m.b as usize) % p;
            let ic = (p - m.c as usize) % p;
            let id_c = m.a as usize;
            let v = s.norm_id(ia, ib, ic, id_c);
            s.inv_elem[u] = v;
        }
        for u in 0..(n_pgl as u32) {
            if u == id { continue; }
            let v = s.inv_elem[u as usize];
            if u == v {
                if s.is_psl[u as usize] { s.psl_invs.push(u); }
                else { s.odd_invs.push(u); }
            } else if u < v {
                if s.is_psl[u as usize] { s.psl_pairs.push((u, v)); }
                else { s.odd_pairs.push((u, v)); }
            }
        }
        s
    }

    #[inline(always)]
    fn norm_id(&self, a: usize, b: usize, c: usize, d: usize) -> u32 {
        let p = self.p;
        if a != 0 {
            let ia = unsafe { *self.inv.get_unchecked(a) as usize };
            let nb = (b * ia) % p;
            let nc = (c * ia) % p;
            let nd = (d * ia) % p;
            unsafe { *self.code_to_id.get_unchecked((nb * p + nc) * p + nd) }
        } else {
            let ib = unsafe { *self.inv.get_unchecked(b) as usize };
            let nc = (c * ib) % p;
            let nd = (d * ib) % p;
            let p3 = p * p * p;
            unsafe { *self.code_to_id.get_unchecked(p3 + nc * p + nd) }
        }
    }

    #[inline(always)]
    fn mul(&self, u: u32, v: u32) -> u32 {
        let p = self.p;
        let x = unsafe { *self.elems.get_unchecked(u as usize) };
        let y = unsafe { *self.elems.get_unchecked(v as usize) };
        let a = (x.a as usize * y.a as usize + x.b as usize * y.c as usize) % p;
        let b = (x.a as usize * y.b as usize + x.b as usize * y.d as usize) % p;
        let c = (x.c as usize * y.a as usize + x.d as usize * y.c as usize) % p;
        let d = (x.c as usize * y.b as usize + x.d as usize * y.d as usize) % p;
        self.norm_id(a, b, c, d)
    }
}

struct BfsScratch {
    vis: Vec<u32>,
    dist: Vec<u8>,
    queue: Vec<(u32, u8)>, // (vertex, forbidden_back_edge_idx)
    stamp: u32,
}

impl BfsScratch {
    fn new(n: usize) -> Self {
        Self { vis: vec![0; n], dist: vec![0; n], queue: Vec::with_capacity(262_144), stamp: 1 }
    }

    fn next_stamp(&mut self) -> u32 {
        self.stamp = self.stamp.wrapping_add(1);
        if self.stamp == 0 {
            self.vis.fill(0);
            self.stamp = 1;
        }
        self.stamp
    }

    // Fast check: returns true iff Cayley(G, gens) has NO cycle of length < target_girth.
    // `inv_idx[i]` is the index in `gens` of `gens[i]^{-1}`.
    // If `is_bipartite` is true and `target_girth` is even (2m+2), odd cycles cannot exist so max_expand = m - 1!
    fn has_girth_at_least(&mut self, grp: &CompactPGL, gens: &[u32], inv_idx: &[u8], target_girth: usize, is_bipartite: bool) -> bool {
        let st = self.next_stamp();
        let k = gens.len();
        self.queue.clear();
        let id = grp.id;
        self.vis[id as usize] = st;
        self.dist[id as usize] = 0;
        self.queue.push((id, 255));

        let max_expand_dep = if is_bipartite && target_girth % 2 == 0 {
            (target_girth / 2) - 2
        } else {
            (target_girth - 1) / 2
        };

        let mut head = 0usize;
        while head < self.queue.len() {
            let (u, forbid) = self.queue[head];
            head += 1;
            let du = self.dist[u as usize] as usize;
            if du > max_expand_dep { break; }
            for gi in 0..k {
                if gi as u8 == forbid { continue; }
                let v = grp.mul(u, gens[gi]);
                if unsafe { *self.vis.get_unchecked(v as usize) } == st {
                    let dv = unsafe { *self.dist.get_unchecked(v as usize) } as usize;
                    if dv + du + 1 < target_girth {
                        return false;
                    }
                } else {
                    unsafe {
                        *self.vis.get_unchecked_mut(v as usize) = st;
                        *self.dist.get_unchecked_mut(v as usize) = (du + 1) as u8;
                    }
                    if du < max_expand_dep {
                        self.queue.push((v, inv_idx[gi]));
                    }
                }
            }
        }
        true
    }

    // Exact girth + connected component order from `id`
    fn exact_girth_and_comp(&mut self, grp: &CompactPGL, gens: &[u32], inv_idx: &[u8]) -> (usize, usize) {
        let st = self.next_stamp();
        let k = gens.len();
        self.queue.clear();
        let id = grp.id;
        self.vis[id as usize] = st;
        self.dist[id as usize] = 0;
        self.queue.push((id, 255));

        let mut best_girth = usize::MAX;
        let mut head = 0usize;
        while head < self.queue.len() {
            let (u, forbid) = self.queue[head];
            head += 1;
            let du = self.dist[u as usize] as usize;
            for gi in 0..k {
                if gi as u8 == forbid { continue; }
                let v = grp.mul(u, gens[gi]);
                if self.vis[v as usize] == st {
                    let dv = self.dist[v as usize] as usize;
                    let cyc = dv + du + 1;
                    if cyc < best_girth { best_girth = cyc; }
                } else {
                    self.vis[v as usize] = st;
                    self.dist[v as usize] = (du + 1) as u8;
                    self.queue.push((v, inv_idx[gi]));
                }
            }
        }
        (best_girth, self.queue.len())
    }
}

#[derive(Clone, Debug)]
struct Hit {
    k: usize,
    exact_girth: usize,
    comp_order: usize,
    p: usize,
    mode: String,
    gens: Vec<Mat2>,
}

fn sota_map() -> HashMap<(usize, usize), usize> {
    let mut m = HashMap::new();
    // Girth 9 SOTA (Dec 2026)
    for &(k, ub) in &[
        (4, 270), (5, 1056), (6, 3420), (7, 9324), (8, 38871), (9, 65536),
        (10, 104976), (11, 118098), (12, 292820), (13, 322102), (14, 685464),
        (15, 742586), (16, 1966080), (17, 1966080), (18, 2097152), (19, 2839714), (20, 4691556),
    ] { m.insert((k, 9), ub); }
    // Girth 10 SOTA (Dec 2026)
    for &(k, ub) in &[
        (4, 320), (5, 1296), (6, 4896), (7, 33614), (8, 104976), (9, 118098),
        (10, 292820), (11, 322102), (12, 685464), (13, 742586), (14, 2338588),
        (15, 2505630), (16, 2672672), (17, 2839714), (18, 4691556), (19, 4952198), (20, 11193640),
    ] { m.insert((k, 10), ub); }
    // Girth 11 SOTA (Dec 2026)
    for &(k, ub) in &[
        (4, 712), (5, 2656), (6, 7780), (7, 235298), (8, 39177), (9, 74368),
        (10, 132811), (11, 3543122), (12, 8911032), (13, 9653618), (14, 39755996),
        (15, 42595710), (16, 45435424), (17, 48275138), (18, 89139564), (19, 94091762), (20, 257453720),
    ] { m.insert((k, 11), ub); }
    // Girth 12 SOTA (Dec 2026)
    for &(k, ub) in &[
        (7, 31556), (11, 314116), (13, 729404), (15, 1957376), (16, 2072576), (19, 4911044),
    ] { m.insert((k, 12), ub); }
    // Girth 13 & 14 SOTA (Dec 2026)
    for &(k, ub) in &[
        (4, 5720), (5, 781250), (6, 9882516), (7, 11529602), (8, 76527504), (9, 86093442),
        (10, 389743420), (11, 428717762), (12, 1505964408), (13, 1631461442), (14, 11489482844),
        (15, 12310160190), (16, 13130837536), (17, 13951514882), (18, 32179382604), (19, 33967126082), (20, 136193017880),
    ] {
        m.insert((k, 13), ub);
        m.insert((k, 14), if k == 4 { 9744 } else { ub });
    }
    // Girth 15 & 16 SOTA (Dec 2026)
    for &(k, ub) in &[
        (4, 3125000), (5, 3906250), (6, 69177612), (7, 80707214), (8, 688747536), (9, 774840978),
        (10, 4287177620), (11, 4715895382), (12, 19577537304), (13, 21208998746), (14, 195321208348),
        (15, 209272723230), (16, 223224238112), (17, 237175752994), (18, 611408269476), (19, 645375395558), (20, 3132439411240),
    ] {
        m.insert((k, 15), ub);
        m.insert((k, 16), ub);
    }
    m
}

#[inline(always)]
fn xorshift64(s: &mut u64) -> u64 {
    let mut x = *s;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *s = x;
    x
}

fn greedy_hunt(
    grp: &CompactPGL,
    target_girth: usize,
    bipartite: bool,
    restarts: usize,
    max_probe_per_step: usize,
    sota: &HashMap<(usize, usize), usize>,
    best: &Arc<Mutex<HashMap<(usize, usize), Hit>>>,
) {
    let order_est = if bipartite { grp.n_pgl } else { grp.n_psl };
    // Check if there is any k in 4..=20 where order_est < SOTA(k, target_girth)
    let mut any_needed = false;
    for k in 4..=20 {
        let cur = {
            let g = best.lock().unwrap();
            g.get(&(k, target_girth)).map(|h| h.comp_order).or_else(|| sota.get(&(k, target_girth)).copied()).unwrap_or(0)
        };
        if order_est < cur { any_needed = true; break; }
    }
    if !any_needed { return; }

    let inv_pool = if bipartite { &grp.odd_invs } else { &grp.psl_invs };
    let pair_pool = if bipartite { &grp.odd_pairs } else { &grp.psl_pairs };
    if pair_pool.is_empty() { return; }

    let n_threads = 8usize;
    let per_thread = (restarts + n_threads - 1) / n_threads;

    thread::scope(|sc| {
        for tid in 0..n_threads {
            let best_cl = Arc::clone(best);
            sc.spawn(move || {
                let mut bfs = BfsScratch::new(grp.n_pgl);
                let mut rng = 0x9E3779B97F4A7C15u64 ^ ((tid as u64 + 1) * 0xBF58476D1CE4E5B9) ^ ((grp.p as u64) << 32) ^ (target_girth as u64);
                let mut gens: Vec<u32> = Vec::with_capacity(24);
                let mut inv_idx: Vec<u8> = Vec::with_capacity(24);

                for r in 0..per_thread {
                    gens.clear();
                    inv_idx.clear();
                    // Alternate parity of starting degree: half restarts start with 1 involution (gives odd k = 3,5,7..), half start empty (gives even k = 2,4,6..),
                    // AND whenever we get stuck on pairs, try adding 1 involution to reach one higher odd k!
                    let start_odd = (r & 1) == 1 && !inv_pool.is_empty();
                    if start_odd {
                        let s0 = inv_pool[(xorshift64(&mut rng) as usize) % inv_pool.len()];
                        gens.push(s0);
                        inv_idx.push(0);
                    }

                    // Greedily add pairs {g, g^{-1}} up to k <= 20
                    while gens.len() + 2 <= 20 {
                        let mut added = false;
                        let n_pairs = pair_pool.len();
                        let start = (xorshift64(&mut rng) as usize) % n_pairs;
                        let stride = ((xorshift64(&mut rng) as usize) | 1) % n_pairs.max(1);
                        let stride = if stride == 0 { 1 } else { stride };
                        let probes = max_probe_per_step.min(n_pairs);
                        for step in 0..probes {
                            let (u, v) = pair_pool[(start + step * stride) % n_pairs];
                            if gens.contains(&u) { continue; }
                            let idx = gens.len() as u8;
                            gens.push(u);
                            gens.push(v);
                            inv_idx.push(idx + 1);
                            inv_idx.push(idx);
                            if bfs.has_girth_at_least(grp, &gens, &inv_idx, target_girth, bipartite) {
                                added = true;
                                break;
                            } else {
                                gens.pop();
                                gens.pop();
                                inv_idx.pop();
                                inv_idx.pop();
                            }
                        }
                        if added && gens.len() >= 4 {
                            record_if_better(grp, &mut bfs, &gens, &inv_idx, bipartite, sota, &best_cl);
                            // Also probe 1 involution on top of an even-k set to hit odd k = gens.len() + 1!
                            if !start_odd && gens.len() < 20 && !inv_pool.is_empty() {
                                let n_inv = inv_pool.len();
                                let istart = (xorshift64(&mut rng) as usize) % n_inv;
                                let iprobes = (max_probe_per_step / 2).max(64).min(n_inv);
                                for step in 0..iprobes {
                                    let w = inv_pool[(istart + step) % n_inv];
                                    if gens.contains(&w) { continue; }
                                    let idx = gens.len() as u8;
                                    gens.push(w);
                                    inv_idx.push(idx);
                                    if bfs.has_girth_at_least(grp, &gens, &inv_idx, target_girth, bipartite) {
                                        record_if_better(grp, &mut bfs, &gens, &inv_idx, bipartite, sota, &best_cl);
                                        gens.pop();
                                        inv_idx.pop();
                                        break;
                                    }
                                    gens.pop();
                                    inv_idx.pop();
                                }
                            }
                        }
                        if !added { break; }
                    }
                }
            });
        }
    });
}

fn record_if_better(
    grp: &CompactPGL,
    bfs: &mut BfsScratch,
    gens: &[u32],
    inv_idx: &[u8],
    bipartite: bool,
    sota: &HashMap<(usize, usize), usize>,
    best: &Arc<Mutex<HashMap<(usize, usize), Hit>>>,
) {
    let k = gens.len();
    let est = if bipartite { grp.n_pgl } else { grp.n_psl };
    // Quick check before running full-group exact girth BFS (in case est >= current best for all girths)
    let worth_checking = {
        let g = best.lock().unwrap();
        (9..=16).any(|gg| {
            let cur = g.get(&(k, gg)).map(|h| h.comp_order).or_else(|| sota.get(&(k, gg)).copied()).unwrap_or(0);
            est < cur
        })
    };
    if !worth_checking { return; }

    let (exact_g, comp_n) = bfs.exact_girth_and_comp(grp, gens, inv_idx);
    if !(9..=16).contains(&exact_g) { return; }

    let mut lock = best.lock().unwrap();
    let cur = lock.get(&(k, exact_g)).map(|h| h.comp_order).or_else(|| sota.get(&(k, exact_g)).copied()).unwrap_or(0);
    if comp_n < cur {
        let mode = if bipartite { format!("PGL2_BIP(p={})", grp.p) } else { format!("PSL2(p={})", grp.p) };
        let sota_v = sota.get(&(k, exact_g)).copied().unwrap_or(cur);
        println!("*** NEW WORLD RECORD ({:2}, {:2}): {:11} -> {:9} (p={:3}, {}) ***", k, exact_g, sota_v, comp_n, grp.p, mode);
        lock.insert((k, exact_g), Hit {
            k, exact_girth: exact_g, comp_order: comp_n, p: grp.p, mode,
            gens: gens.iter().map(|&u| grp.elems[u as usize]).collect(),
        });
    }
}

fn main() {
    let sota = sota_map();
    let best: Arc<Mutex<HashMap<(usize, usize), Hit>>> = Arc::new(Mutex::new(HashMap::new()));

    // Primes from 23 up to 127!
    let primes = [
        23usize, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127
    ];

    for &p in &primes {
        let grp = CompactPGL::new(p);
        println!("--- p = {:3} | |PSL| = {:7}, |PGL| = {:7} ---", p, grp.n_psl, grp.n_pgl);
        // 1. Girth 9 in PSL(2, p)
        if p <= 127 {
            let (restarts, probes) = if p <= 59 { (128, 3000) } else if p <= 89 { (64, 2000) } else { (32, 1500) };
            greedy_hunt(&grp, 9, false, restarts, probes, &sota, &best);
        }
        // 2. Girth 10 in PGL(2, p) bipartite
        if p <= 109 {
            let (restarts, probes) = if p <= 53 { (128, 3000) } else if p <= 79 { (64, 2000) } else { (32, 1500) };
            greedy_hunt(&grp, 10, true, restarts, probes, &sota, &best);
        }
        // 3. Girth 11 in PSL(2, p) (check for k >= 7 where SOTA is 235k..257M!)
        if p >= 37 && p <= 127 {
            greedy_hunt(&grp, 11, false, 48, 2000, &sota, &best);
        }
        // 4. Girth 13 in PSL(2, p) & Girth 14 in PGL(2, p) bipartite!
        if p >= 41 && p <= 127 {
            greedy_hunt(&grp, 13, false, 48, 2500, &sota, &best);
            greedy_hunt(&grp, 14, true, 48, 2500, &sota, &best);
        }
        // 5. Girth 15 in PSL(2, p) & Girth 16 in PGL(2, p) bipartite!
        if p >= 53 && p <= 127 {
            greedy_hunt(&grp, 15, false, 32, 2500, &sota, &best);
            greedy_hunt(&grp, 16, true, 32, 2500, &sota, &best);
        }
    }

    // Save JSON
    let lock = best.lock().unwrap();
    let mut out = String::from("[\n");
    let mut keys: Vec<_> = lock.keys().cloned().collect();
    keys.sort_by_key(|&(k, g)| (g, k));
    for (i, key) in keys.iter().enumerate() {
        let h = &lock[key];
        let gs: Vec<String> = h.gens.iter().map(|m| format!("[{},{},{},{}]", m.a, m.b, m.c, m.d)).collect();
        out.push_str(&format!(
            "  {{\"k\": {}, \"girth\": {}, \"order\": {}, \"p\": {}, \"mode\": \"{}\", \"gens\": [{}]}}{}\n",
            h.k, h.exact_girth, h.comp_order, h.p, h.mode, gs.join(","),
            if i + 1 < keys.len() { "," } else { "" }
        ));
    }
    out.push_str("]\n");
    let mut f = File::create(r"c:\Users\hashi\AI B\cage_problem_2026\pgl_psl_high_k_records.json").unwrap();
    f.write_all(out.as_bytes()).unwrap();
    println!("=== Saved {} strict world-record Cayley graphs to pgl_psl_high_k_records.json ===", keys.len());
}
