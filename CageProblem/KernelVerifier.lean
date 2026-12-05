module

public import CageProblem.Basic
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Pure-Kernel Exact-Girth & Regularity Certifier (`0 native_decide`, `0 sorry`)

This module provides a pure-kernel boolean verifier `checkRegularGirth n k g adj cyc` whose
reduction uses **strictly evaluated `List Bool` pull-steps** (`O(n · k)` work per step, zero lazy
thunk towers, zero `WellFounded.fix`, zero `Lean.ofReduceBool` / `native_decide`).
-/

@[expose] public section

namespace CageProblem.KernelVerifier

open SimpleGraph

/-- Boolean lookup of whether `v` appears in list `xs`. -/
def memNat (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: xs => (x == v) || memNat v xs

lemma memNat_iff {v : ℕ} {xs : List ℕ} : memNat v xs = true ↔ v ∈ xs := by
  induction xs with
  | nil => simp [memNat]
  | cons x xs ih =>
    simp only [memNat, Bool.or_eq_true, beq_iff_eq, ih, List.mem_cons]
    tauto

/-- Structural `Nat` strict comparison (`Nat.ble (x + 1) y` reduces in $O(1)$ in GMP kernel). -/
def ltBool (x y : ℕ) : Bool := Nat.ble (x + 1) y

lemma ltBool_iff {x y : ℕ} : ltBool x y = true ↔ x < y := by
  simp [ltBool, Nat.ble_eq]

/-- Boolean strict sortedness check (`x₀ < x₁ < ...`), implying `List.Nodup`. -/
def isStrictSorted : List ℕ → Bool
  | [] => true
  | [_] => true
  | x :: y :: rest => ltBool x y && isStrictSorted (y :: rest)

lemma strictSorted_head_lt {x : ℕ} {xs : List ℕ}
    (h : isStrictSorted (x :: xs) = true) : ∀ z ∈ xs, x < z := by
  induction xs generalizing x with
  | nil => intro z hz; cases hz
  | cons y rest ih =>
    simp only [isStrictSorted, Bool.and_eq_true, ltBool_iff] at h
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact h.1
    · exact lt_trans h.1 (ih h.2 z hz')

lemma nodup_of_isStrictSorted {xs : List ℕ} (h : isStrictSorted xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    rw [List.nodup_cons]
    refine ⟨fun hx => lt_irrefl x (strictSorted_head_lt h x hx), ?_⟩
    cases rest with
    | nil => exact List.nodup_nil
    | cons y rest' =>
      simp only [isStrictSorted, Bool.and_eq_true] at h
      exact ih h.2

/-- Fetch neighbor list of `u`, defaulting to `[]`. -/
def getRow (adj : List (List ℕ)) (u : ℕ) : List ℕ :=
  adj.getD u []

/-- Boolean adjacency predicate. -/
def adjBool (adj : List (List ℕ)) (u v : ℕ) : Bool :=
  memNat v (getRow adj u)

/-- Check `∀ i < n, f i = true`. -/
def allRange (n : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range n).all f

lemma allRange_iff {n : ℕ} {f : ℕ → Bool} :
    allRange n f = true ↔ ∀ i < n, f i = true := by
  simp [allRange, List.all_eq_true, List.mem_range]

/-- Check regularity, bounds, irreflexivity, strict sortedness, and symmetry of `adj`. -/
def checkGraphWF (n k : ℕ) (adj : List (List ℕ)) : Bool :=
  (adj.length == n) &&
  allRange n (fun u =>
    let row := getRow adj u
    (row.length == k) &&
    isStrictSorted row &&
    row.all (fun v => ltBool v n && (v != u) && adjBool adj v u))

/-- Build a `SimpleGraph (Fin n)` from a well-formed `adj`. -/
def mkGraph (n : ℕ) (adj : List (List ℕ))
    (hsym : ∀ u < n, ∀ v < n, adjBool adj u v = true → adjBool adj v u = true)
    (hirr : ∀ u < n, adjBool adj u u = false) : SimpleGraph (Fin n) where
  Adj x y := adjBool adj x.1 y.1 = true
  symm := ⟨fun x y h => hsym x.1 x.2 y.1 y.2 h⟩
  loopless := ⟨fun x h => by rw [hirr x.1 x.2] at h; cases h⟩

instance (n : ℕ) (adj : List (List ℕ))
    (hsym : ∀ u < n, ∀ v < n, adjBool adj u v = true → adjBool adj v u = true)
    (hirr : ∀ u < n, adjBool adj u u = false) :
    DecidableRel (mkGraph n adj hsym hirr).Adj :=
  fun x y => inferInstanceAs (Decidable (adjBool adj x.1 y.1 = true))

lemma wf_extract {n k : ℕ} {adj : List (List ℕ)} (hwf : checkGraphWF n k adj = true) :
    adj.length = n ∧
    (∀ u < n, (getRow adj u).length = k) ∧
    (∀ u < n, (getRow adj u).Nodup) ∧
    (∀ u < n, ∀ v ∈ getRow adj u, v < n) ∧
    (∀ u < n, adjBool adj u u = false) ∧
    (∀ u < n, ∀ v < n, adjBool adj u v = true → adjBool adj v u = true) := by
  simp only [checkGraphWF, Bool.and_eq_true, beq_iff_eq, allRange_iff] at hwf
  obtain ⟨hlen, hrows⟩ := hwf
  refine ⟨hlen, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; exact (hrows u hu).1.1
  · intro u hu; exact nodup_of_isStrictSorted (hrows u hu).1.2
  · intro u hu v hv
    have hall := List.all_eq_true.mp (hrows u hu).2 v hv
    simp only [Bool.and_eq_true, ltBool_iff] at hall
    exact hall.1.1
  · intro u hu
    by_contra h
    rw [Bool.not_eq_false] at h
    have hv : u ∈ getRow adj u := memNat_iff.mp h
    have hall := List.all_eq_true.mp (hrows u hu).2 u hv
    simp only [Bool.and_eq_true, bne_iff_ne] at hall
    exact hall.1.2 rfl
  · intro u hu v _ huv
    have hv : v ∈ getRow adj u := memNat_iff.mp huv
    have hall := List.all_eq_true.mp (hrows u hu).2 v hv
    simp only [Bool.and_eq_true] at hall
    exact hall.2

lemma mkGraph_degree_eq {n k : ℕ} {adj : List (List ℕ)} (hwf : checkGraphWF n k adj = true)
    (hsym : ∀ u < n, ∀ v < n, adjBool adj u v = true → adjBool adj v u = true)
    (hirr : ∀ u < n, adjBool adj u u = false) (x : Fin n) :
    ((mkGraph n adj hsym hirr).neighborSet x).ncard = k := by
  obtain ⟨_, hlen, hnodup, hlt, _, _⟩ := wf_extract hwf
  let G := mkGraph n adj hsym hirr
  rw [ncard_neighborSet_eq_degree, ← card_neighborFinset_eq_degree]
  let rowFin : List (Fin n) := (getRow adj x.1).pmap Fin.mk (fun v hv => hlt x.1 x.2 v hv)
  have hnodupFin : rowFin.Nodup := by
    refine List.Nodup.pmap ?_ (hnodup x.1 x.2)
    intro a _ b _ h; exact Fin.val_eq_of_eq h
  have heq : G.neighborFinset x = rowFin.toFinset := by
    ext y
    simp only [mem_neighborFinset, List.mem_toFinset, rowFin, List.mem_pmap]
    constructor
    · intro hadj
      exact ⟨y.1, memNat_iff.mp hadj, Fin.eta y _⟩
    · rintro ⟨v, hv, rfl⟩
      exact memNat_iff.mpr hv
  rw [heq, List.toFinset_card_of_nodup hnodupFin]
  simp [rowFin, hlen x.1 x.2]

/-! ### Part 1: Cycle Witness Check (`G.egirth ≤ g`) -/

def isNodupBool : List ℕ → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && isNodupBool xs

lemma nodup_of_isNodupBool {xs : List ℕ} (h : isNodupBool xs = true) : xs.Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    simp only [isNodupBool, Bool.and_eq_true, Bool.not_eq_true'] at h
    rw [List.nodup_cons]
    refine ⟨fun hx => ?_, ih h.2⟩
    have := memNat_iff.mpr hx
    rw [h.1] at this; cases this

def checkCycleWitness (n g : ℕ) (adj : List (List ℕ)) (cyc : List ℕ) : Bool :=
  Nat.ble 3 g &&
  (cyc.length == g) &&
  isNodupBool cyc &&
  cyc.all (fun v => ltBool v n) &&
  allRange g (fun i =>
    let u := cyc.getD i 0
    let v := cyc.getD ((i + 1) % g) 0
    adjBool adj u v)

private lemma fin_sub_eq_one_mod {g : ℕ} {x y : Fin g}
    (h : (x - y).val = 1) : x.1 = (y.1 + 1) % g := by
  have hdef : (x - y).val = (g - y.1 + x.1) % g := Fin.val_sub x y
  rcases le_or_gt y.1 x.1 with hle | hgt
  · have hmod : (g - y.1 + x.1) % g = x.1 - y.1 := by
      have heq : g - y.1 + x.1 = g + (x.1 - y.1) := by omega
      rw [heq, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    have hx : x.1 = y.1 + 1 := by omega
    rw [hx, Nat.mod_eq_of_lt (by omega)]
  · have hmod : (g - y.1 + x.1) % g = g - y.1 + x.1 :=
      Nat.mod_eq_of_lt (by omega)
    have hy : y.1 + 1 = g := by omega
    have hx : x.1 = 0 := by omega
    rw [hy, Nat.mod_self, hx]

lemma egirth_le_of_cycleWitness {n g : ℕ} {adj : List (List ℕ)} {cyc : List ℕ}
    (hsym : ∀ u < n, ∀ v < n, adjBool adj u v = true → adjBool adj v u = true)
    (hirr : ∀ u < n, adjBool adj u u = false)
    (hcyc : checkCycleWitness n g adj cyc = true) :
    (mkGraph n adj hsym hirr).egirth ≤ g := by
  simp only [checkCycleWitness, Bool.and_eq_true, Nat.ble_eq, beq_iff_eq,
    List.all_eq_true, ltBool_iff, allRange_iff] at hcyc
  obtain ⟨⟨⟨⟨hg3, hlen⟩, hndB⟩, hlt⟩, hadj⟩ := hcyc
  have hnd : cyc.Nodup := nodup_of_isNodupBool hndB
  let G := mkGraph n adj hsym hirr
  have hgetLt (i : Fin g) : cyc[i.1]'(by omega) < n :=
    hlt _ (List.getElem_mem _)
  have hgetD (i : ℕ) (hi : i < g) : cyc.getD i 0 = cyc[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
  let f : Fin g → Fin n := fun i => ⟨cyc[i.1]'(by omega), hgetLt i⟩
  have hfinj : Function.Injective f := by
    intro i j hij
    have hval : cyc[i.1]'(by omega) = cyc[j.1]'(by omega) := congrArg Fin.val hij
    have hinj := List.nodup_iff_injective_getElem.mp hnd
    have hidx : (⟨i.1, by omega⟩ : Fin cyc.length) = ⟨j.1, by omega⟩ := hinj hval
    exact Fin.ext (Fin.mk.inj hidx)
  have step_adj (a : Fin g) : G.Adj (f a) (f ⟨(a.1 + 1) % g, Nat.mod_lt _ (by omega)⟩) := by
    have ha := hadj a.1 a.2
    rw [hgetD a.1 a.2, hgetD ((a.1 + 1) % g) (Nat.mod_lt _ (by omega))] at ha
    exact ha
  have hfhom : ∀ {i j : Fin g}, (cycleGraph g).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    rw [cycleGraph_adj'] at hij
    rcases hij with h1 | h2
    · have hi_eq : i = ⟨(j.1 + 1) % g, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (fin_sub_eq_one_mod h1)
      rw [hi_eq]
      exact (step_adj j).symm
    · have hj_eq : j = ⟨(i.1 + 1) % g, Nat.mod_lt _ (by omega)⟩ :=
        Fin.ext (fin_sub_eq_one_mod h2)
      rw [hj_eq]
      exact step_adj i
  have hcont : cycleGraph g ⊑ G := ⟨⟨⟨f, hfhom⟩, hfinj⟩⟩
  obtain ⟨v, p, hpCyc, hpLen⟩ := (cycleGraph_isContained_iff (by omega)).mp hcont
  calc
    G.egirth ≤ p.length := hpCyc.egirth_le_length
    _ = g := by exact_mod_cast hpLen

/-! ### Part 2: Strict Pull-Based `List Bool` Reachability (`O(n · k)` per step, zero thunk tower) -/

/-- Force a `Bool` before consing onto `List Bool` so WHNF evaluates each step eagerly! -/
def strictMapAux (f : ℕ → Bool) : List ℕ → List Bool → List Bool
  | [], acc => acc.reverse
  | v :: vs, acc =>
    match f v with
    | true => strictMapAux f vs (true :: acc)
    | false => strictMapAux f vs (false :: acc)

lemma strictMapAux_eq_map (f : ℕ → Bool) (xs : List ℕ) (acc : List Bool) :
    strictMapAux f xs acc = acc.reverse ++ xs.map f := by
  induction xs generalizing acc with
  | nil => simp [strictMapAux]
  | cons v vs ih =>
    simp only [strictMapAux]
    cases hv : f v <;> simp [ih, hv, List.reverse_cons, List.append_assoc]

/-- One pull-step: vertex `v < n` is reachable iff already in `R` or adjacent to some `u` in `R`
via an edge other than `{a, b}`. -/
def stepPull (n a b : ℕ) (adj : List (List ℕ)) (R : List Bool) : List Bool :=
  strictMapAux (fun v =>
    R.getD v false ||
    (getRow adj v).any (fun u =>
      !((u == a && v == b) || (u == b && v == a)) && R.getD u false))
    (List.range n) []

lemma stepPull_eq_map (n a b : ℕ) (adj : List (List ℕ)) (R : List Bool) :
    stepPull n a b adj R =
      (List.range n).map (fun v =>
        R.getD v false ||
        (getRow adj v).any (fun u =>
          !((u == a && v == b) || (u == b && v == a)) && R.getD u false)) := by
  simp [stepPull, strictMapAux_eq_map]

lemma getD_stepPull {n a b v : ℕ} {adj : List (List ℕ)} {R : List Bool} (hv : v < n) :
    (stepPull n a b adj R).getD v false =
      (R.getD v false ||
        (getRow adj v).any (fun u =>
          !((u == a && v == b) || (u == b && v == a)) && R.getD u false)) := by
  rw [stepPull_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hv, Option.map_some, Option.getD_some]

/-- `t`-step strict pull-expansion avoiding `{a, b}`. Match on `R'`'s head forces WHNF eagerness! -/
def iterPull (n a b : ℕ) (adj : List (List ℕ)) : ℕ → List Bool → List Bool
  | 0, R => R
  | t + 1, R =>
    let R' := stepPull n a b adj R
    match R' with
    | [] => iterPull n a b adj t []
    | x :: xs => iterPull n a b adj t (x :: xs)

lemma iterPull_succ (n a b : ℕ) (adj : List (List ℕ)) (t : ℕ) (R : List Bool) :
    iterPull n a b adj (t + 1) R = iterPull n a b adj t (stepPull n a b adj R) := by
  simp only [iterPull]
  cases stepPull n a b adj R <;> rfl

lemma getD_iterPull_mono {n a b t w : ℕ} {adj : List (List ℕ)} {R : List Bool}
    (hwlt : w < n) (hw : R.getD w false = true) :
    (iterPull n a b adj t R).getD w false = true := by
  induction t generalizing R with
  | zero => exact hw
  | succ t ih =>
    rw [iterPull_succ]
    apply ih
    rw [getD_stepPull hwlt, hw, Bool.true_or]

lemma getD_iterPull_walk {n : ℕ} {adj : List (List ℕ)}
    (hsym : ∀ u < n, ∀ v < n, adjBool adj u v = true → adjBool adj v u = true)
    (hirr : ∀ u < n, adjBool adj u u = false)
    {a b x y : Fin n} (p : (mkGraph n adj hsym hirr).Walk x y)
    (hedges : s(a, b) ∉ p.edges) {t : ℕ} (ht : p.length ≤ t) {R : List Bool}
    (hx : R.getD x.1 false = true) :
    (iterPull n a.1 b.1 adj t R).getD y.1 false = true := by
  induction p generalizing t R with
  | @nil u => exact getD_iterPull_mono u.2 hx
  | @cons u v z huv q ih =>
    cases t with
    | zero => simp at ht
    | succ t' =>
      simp only [Walk.length_cons, Nat.succ_le_succ_iff] at ht
      simp only [Walk.edges_cons, List.mem_cons, not_or] at hedges
      have hnot : ¬ ((u.1 = a.1 ∧ v.1 = b.1) ∨ (u.1 = b.1 ∧ v.1 = a.1)) := by
        rintro (⟨hua, hvb⟩ | ⟨hub, hva⟩)
        · exact hedges.1 (by rw [Fin.ext hua, Fin.ext hvb])
        · exact hedges.1 (by rw [Fin.ext hub, Fin.ext hva, Sym2.eq_swap])
      have hu_in_v : u.1 ∈ getRow adj v.1 := memNat_iff.mp (hsym u.1 u.2 v.1 v.2 huv)
      have hstep : (stepPull n a.1 b.1 adj R).getD v.1 false = true := by
        rw [getD_stepPull v.2, Bool.or_eq_true]
        right
        rw [List.any_eq_true]
        refine ⟨u.1, hu_in_v, ?_⟩
        simp only [Bool.and_eq_true, hx, and_true, Bool.not_eq_true',
          Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne]
        tauto
      rw [iterPull_succ]
      exact ih hedges.2 ht hstep

/-- Initial `List Bool` of length `n` with only index `b` set to `true`. -/
def initPull (n b : ℕ) : List Bool :=
  strictMapAux (fun i => i == b) (List.range n) []

lemma getD_initPull_self {n b : ℕ} (hb : b < n) :
    (initPull n b).getD b false = true := by
  simp [initPull, strictMapAux_eq_map, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range hb]

/-- Check undirected edges `a < b`: `a` is unreachable from `b` in `≤ g - 2` pull-steps. -/
def checkNoShortCycles (n g : ℕ) (adj : List (List ℕ)) : Bool :=
  allRange n (fun a =>
    (getRow adj a).all (fun b =>
      if ltBool a b then
        !((iterPull n a b adj (g - 2) (initPull n b)).getD a false)
      else
        true))

lemma le_egirth_of_noShortCycles {n g : ℕ} {adj : List (List ℕ)}
    (hsym : ∀ u < n, ∀ v < n, adjBool adj u v = true → adjBool adj v u = true)
    (hirr : ∀ u < n, adjBool adj u u = false)
    (hnoshort : checkNoShortCycles n g adj = true) :
    (g : ℕ∞) ≤ (mkGraph n adj hsym hirr).egirth := by
  let G := mkGraph n adj hsym hirr
  rw [le_egirth]
  intro a w hw
  by_contra! hlt
  have hwlen : w.length < g := by exact_mod_cast hlt
  cases hw_eq : w with
  | nil => exact hw.ne_nil hw_eq
  | @cons _ b _ hab p =>
    rw [hw_eq] at hw hwlen
    have hedges : s(a, b) ∉ p.edges := (List.nodup_cons.mp hw.edges_nodup).1
    have hplen : p.length ≤ g - 2 := by simp only [Walk.length_cons] at hwlen; omega
    simp only [checkNoShortCycles, allRange_iff, List.all_eq_true] at hnoshort
    rcases lt_trichotomy a.1 b.1 with hab_lt | heq | hba_lt
    · have hreach := getD_iterPull_walk hsym hirr p hedges hplen (getD_initPull_self b.2)
      have hrow := hnoshort a.1 a.2 b.1 (memNat_iff.mp hab)
      have hltB : ltBool a.1 b.1 = true := ltBool_iff.mpr hab_lt
      simp only [hltB, ↓reduceIte, Bool.not_eq_true'] at hrow
      rw [hreach] at hrow; cases hrow
    · exact G.loopless.irrefl a (Fin.ext heq ▸ hab)
    · have hedges' : s(b, a) ∉ p.reverse.edges := by
        rw [Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]; exact hedges
      have hplen' : p.reverse.length ≤ g - 2 := by rw [Walk.length_reverse]; exact hplen
      have hreach := getD_iterPull_walk hsym hirr p.reverse hedges' hplen' (getD_initPull_self a.2)
      have hrow := hnoshort b.1 b.2 a.1 (memNat_iff.mp hab.symm)
      have hltB : ltBool b.1 a.1 = true := ltBool_iff.mpr hba_lt
      simp only [hltB, ↓reduceIte, Bool.not_eq_true'] at hrow
      rw [hreach] at hrow; cases hrow

/-- Master pure-kernel boolean verifier for `IsRegularOfGirth` on `Fin n`. -/
def checkRegularGirth (n k g : ℕ) (adj : List (List ℕ)) (cyc : List ℕ) : Bool :=
  checkGraphWF n k adj &&
  checkCycleWitness n g adj cyc &&
  checkNoShortCycles n g adj

/-- **Soundness Theorem (`checkRegularGirth_sound`)**:
Whenever `checkRegularGirth n k g adj cyc = true` reduces by `rfl`, `CageUpperBound k g n` holds
(`∃ G : SimpleGraph (Fin n), IsRegularOfGirth G k g`) using only Lean's standard foundational axioms. -/
theorem checkRegularGirth_sound {n k g : ℕ} {adj : List (List ℕ)} {cyc : List ℕ}
    (h : checkRegularGirth n k g adj cyc = true) :
    CageUpperBound k g n := by
  simp only [checkRegularGirth, Bool.and_eq_true] at h
  obtain ⟨⟨hwf, hcyc⟩, hnoshort⟩ := h
  obtain ⟨_, _, _, _, hirr, hsym⟩ := wf_extract hwf
  refine ⟨mkGraph n adj hsym hirr, ?_, ?_⟩
  · intro x
    exact mkGraph_degree_eq hwf hsym hirr x
  · exact le_antisymm
      (egirth_le_of_cycleWitness hsym hirr hcyc)
      (le_egirth_of_noShortCycles hsym hirr hnoshort)

end CageProblem.KernelVerifier
