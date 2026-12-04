/-
  Pure Lean 4.36.0 (Zero-Mathlib, Zero-native_decide) Physical Base Realisation
  for C_13^⊠6 via exact algebraic quotient C_13^6 / Lambda_2 (169-word fibers, 9 active cells).
-/
import C11C13.Ty58

set_option autoImplicit false
set_option maxRecDepth 4000000
set_option maxHeartbeats 0

namespace C11C13.BaseC13

abbrev Syn13 := Nat × Nat × Nat × Nat

/-- Explicit bijection onto the 169-element syndrome fiber syn⁻¹(s0, s1, s2, s3) in (Fin 13)^6. -/
def mkWord13 (s : Syn13) (a c : Nat) : Fin 6 → Fin 13 :=
  fun i => match i.val with
  | 0 => ⟨a % 13, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨(s.1 + 2 * a) % 13, Nat.mod_lt _ (by omega)⟩
  | 2 => ⟨c % 13, Nat.mod_lt _ (by omega)⟩
  | 3 => ⟨(s.2.1 + 11 * c) % 13, Nat.mod_lt _ (by omega)⟩
  | 4 => ⟨s.2.2.1 % 13, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨(s.2.2.2 + a) % 13, Nat.mod_lt _ (by omega)⟩

def validSyn13 (s : Syn13) : Bool :=
  Nat.ble s.1 12 && Nat.ble s.2.1 12 && Nat.ble s.2.2.1 12 && Nat.ble s.2.2.2 12

def subMod13 (t s : Nat) : Nat :=
  if Nat.ble s t then t - s else t + 13 - s

/-- Checks membership in the 28,078-element complement of the 483-element quotient conflict set (3 × 7 × 23 = 483) in O(1) mod-free ops. -/
def synApart13 (s t : Syn13) : Bool :=
  let d2 := subMod13 t.2.2.1 s.2.2.1
  if Nat.ble 2 d2 && Nat.ble d2 11 then true
  else
    let d1 := subMod13 t.2.1 s.2.1
    if Nat.ble 4 d1 && Nat.ble d1 9 then true
    else
      let d0 := subMod13 t.1 s.1
      let d3 := subMod13 t.2.2.2 s.2.2.2
      !(((d0 == 0 || d0 == 1 || d0 == 12) && (d3 == 0 || d3 == 1 || d3 == 12)) ||
        ((d0 == 10 || d0 == 11 || d0 == 12) && (d3 == 11 || d3 == 12 || d3 == 0)) ||
        ((d0 == 1 || d0 == 2 || d0 == 3) && (d3 == 0 || d3 == 1 || d3 == 2)))

theorem subMod13_eq {t s : Nat} (ht : t < 13) (hs : s < 13) :
    subMod13 t s = (t + 13 - s) % 13 := by
  unfold subMod13
  cases h : Nat.ble s t
  · have hlt : t < s := by
      have hne : ¬ (s ≤ t) := by
        intro hle
        have htrue : Nat.ble s t = true := Nat.ble_eq.mpr hle
        rw [h] at htrue
        exact Bool.noConfusion htrue
      omega
    simp; omega
  · have hle : s ≤ t := Nat.le_of_ble_eq_true h
    simp; omega

theorem cycConf13_mod_diff {x y : Nat} (hx : x < 13) (hy : y < 13)
    (h : cycConf 13 ⟨x, hx⟩ ⟨y, hy⟩) :
    (y + 13 - x) % 13 = 0 ∨ (y + 13 - x) % 13 = 1 ∨ (y + 13 - x) % 13 = 12 := by
  simp only [cycConf] at h
  omega

/-- Every single syndrome fiber of size 169 is independent in C_13^⊠6! -/
theorem same_fiber_apart {s : Syn13} {a1 c1 a2 c2 : Nat}
    (_hs : validSyn13 s = true) (ha1 : a1 < 13) (hc1 : c1 < 13) (ha2 : a2 < 13) (hc2 : c2 < 13)
    (hne : a1 ≠ a2 ∨ c1 ≠ c2) :
    ¬ powConf 13 6 (mkWord13 s a1 c1) (mkWord13 s a2 c2) := by
  intro hc
  have h0 := hc ⟨0, by omega⟩
  have h1 := hc ⟨1, by omega⟩
  have h2 := hc ⟨2, by omega⟩
  have h3 := hc ⟨3, by omega⟩
  simp only [mkWord13, cycConf, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2,
             Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] at h0 h1 h2 h3
  omega

/-- Pure linear mod-13 arithmetic: if two coordinates satisfy cycConf 13, their syndrome difference lies in the 483-element conflict set. -/
theorem syn_conflict_d2 {s2 t2 : Nat} (hs : s2 < 13) (ht : t2 < 13)
    (h4 : cycConf 13 ⟨s2 % 13, Nat.mod_lt _ (by omega)⟩ ⟨t2 % 13, Nat.mod_lt _ (by omega)⟩) :
    ¬ (2 ≤ subMod13 t2 s2 ∧ subMod13 t2 s2 ≤ 11) := by
  rw [subMod13_eq ht hs]
  simp only [cycConf, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt ht] at h4
  omega

theorem syn_conflict_d1 {s1 t1 c1 c2 : Nat} (hs : s1 < 13) (ht : t1 < 13) (hc1 : c1 < 13) (hc2 : c2 < 13)
    (h2 : cycConf 13 ⟨c1, hc1⟩ ⟨c2, hc2⟩)
    (h3 : cycConf 13 ⟨(s1 + 11 * c1) % 13, Nat.mod_lt _ (by omega)⟩
                     ⟨(t1 + 11 * c2) % 13, Nat.mod_lt _ (by omega)⟩) :
    ¬ (4 ≤ subMod13 t1 s1 ∧ subMod13 t1 s1 ≤ 9) := by
  rw [subMod13_eq ht hs]
  have hd2 := cycConf13_mod_diff hc1 hc2 h2
  have hd3 := cycConf13_mod_diff (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h3
  rcases hd2 with h | h | h <;> rcases hd3 with k | k | k <;> omega

theorem syn_conflict_d03 {s0 t0 s3 t3 a1 a2 : Nat}
    (hs0 : s0 < 13) (ht0 : t0 < 13) (hs3 : s3 < 13) (ht3 : t3 < 13) (ha1 : a1 < 13) (ha2 : a2 < 13)
    (h0 : cycConf 13 ⟨a1, ha1⟩ ⟨a2, ha2⟩)
    (h1 : cycConf 13 ⟨(s0 + 2 * a1) % 13, Nat.mod_lt _ (by omega)⟩
                     ⟨(t0 + 2 * a2) % 13, Nat.mod_lt _ (by omega)⟩)
    (h5 : cycConf 13 ⟨(s3 + a1) % 13, Nat.mod_lt _ (by omega)⟩
                     ⟨(t3 + a2) % 13, Nat.mod_lt _ (by omega)⟩) :
    let d0 := subMod13 t0 s0
    let d3 := subMod13 t3 s3
    ((d0 = 0 ∨ d0 = 1 ∨ d0 = 12) ∧ (d3 = 0 ∨ d3 = 1 ∨ d3 = 12)) ∨
    ((d0 = 10 ∨ d0 = 11 ∨ d0 = 12) ∧ (d3 = 11 ∨ d3 = 12 ∨ d3 = 0)) ∨
    ((d0 = 1 ∨ d0 = 2 ∨ d0 = 3) ∧ (d3 = 0 ∨ d3 = 1 ∨ d3 = 2)) := by
  dsimp only
  rw [subMod13_eq ht0 hs0, subMod13_eq ht3 hs3]
  have ha := cycConf13_mod_diff ha1 ha2 h0
  have hb := cycConf13_mod_diff (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h1
  have hf := cycConf13_mod_diff (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) h5
  rcases ha with ha | ha | ha
  · left; rcases hb with hb | hb | hb <;> rcases hf with hf | hf | hf <;> omega
  · right; left; rcases hb with hb | hb | hb <;> rcases hf with hf | hf | hf <;> omega
  · right; right; rcases hb with hb | hb | hb <;> rcases hf with hf | hf | hf <;> omega

/-- If two syndromes satisfy synApart13, their entire 169-word fibers are CrossApart in C_13^⊠6! -/
theorem synApart13_sound {s t : Syn13} {a1 c1 a2 c2 : Nat}
    (hs : validSyn13 s = true) (ht : validSyn13 t = true)
    (ha1 : a1 < 13) (hc1 : c1 < 13) (ha2 : a2 < 13) (hc2 : c2 < 13)
    (hap : synApart13 s t = true) :
    ¬ powConf 13 6 (mkWord13 s a1 c1) (mkWord13 t a2 c2) := by
  simp only [validSyn13, Bool.and_eq_true] at hs ht
  have hs0 : s.1 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hs.1.1.1)
  have hs1 : s.2.1 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hs.1.1.2)
  have hs2 : s.2.2.1 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hs.1.2)
  have hs3 : s.2.2.2 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true hs.2)
  have ht0 : t.1 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ht.1.1.1)
  have ht1 : t.2.1 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ht.1.1.2)
  have ht2 : t.2.2.1 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ht.1.2)
  have ht3 : t.2.2.2 < 13 := Nat.lt_succ_of_le (Nat.le_of_ble_eq_true ht.2)
  intro hc
  have h0 : cycConf 13 ⟨a1, ha1⟩ ⟨a2, ha2⟩ := by
    have := hc ⟨0, by omega⟩; simpa [mkWord13, Nat.mod_eq_of_lt ha1, Nat.mod_eq_of_lt ha2] using this
  have h1 : cycConf 13 ⟨(s.1 + 2 * a1) % 13, Nat.mod_lt _ (by omega)⟩
                       ⟨(t.1 + 2 * a2) % 13, Nat.mod_lt _ (by omega)⟩ := by
    have := hc ⟨1, by omega⟩; dsimp only [mkWord13] at this; exact this
  have h2 : cycConf 13 ⟨c1, hc1⟩ ⟨c2, hc2⟩ := by
    have := hc ⟨2, by omega⟩; simpa [mkWord13, Nat.mod_eq_of_lt hc1, Nat.mod_eq_of_lt hc2] using this
  have h3 : cycConf 13 ⟨(s.2.1 + 11 * c1) % 13, Nat.mod_lt _ (by omega)⟩
                       ⟨(t.2.1 + 11 * c2) % 13, Nat.mod_lt _ (by omega)⟩ := by
    have := hc ⟨3, by omega⟩; dsimp only [mkWord13] at this; exact this
  have h4 : cycConf 13 ⟨s.2.2.1 % 13, Nat.mod_lt _ (by omega)⟩
                       ⟨t.2.2.1 % 13, Nat.mod_lt _ (by omega)⟩ := by
    have := hc ⟨4, by omega⟩; dsimp only [mkWord13] at this; exact this
  have h5 : cycConf 13 ⟨(s.2.2.2 + a1) % 13, Nat.mod_lt _ (by omega)⟩
                       ⟨(t.2.2.2 + a2) % 13, Nat.mod_lt _ (by omega)⟩ := by
    have := hc ⟨5, by omega⟩; dsimp only [mkWord13] at this; exact this
  have nd2 := syn_conflict_d2 hs2 ht2 h4
  have nd1 := syn_conflict_d1 hs1 ht1 hc1 hc2 h2 h3
  have hd03 := syn_conflict_d03 hs0 ht0 hs3 ht3 ha1 ha2 h0 h1 h5
  unfold synApart13 at hap
  dsimp only at hap
  split at hap
  · rename_i hcond2
    simp only [Bool.and_eq_true] at hcond2
    exact nd2 ⟨Nat.le_of_ble_eq_true hcond2.1, Nat.le_of_ble_eq_true hcond2.2⟩
  · split at hap
    · rename_i hcond1
      simp only [Bool.and_eq_true] at hcond1
      exact nd1 ⟨Nat.le_of_ble_eq_true hcond1.1, Nat.le_of_ble_eq_true hcond1.2⟩
    · simp only [Bool.not_eq_true', Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hap
      rcases hd03 with ⟨h0', h3'⟩ | ⟨h0', h3'⟩ | ⟨h0', h3'⟩
      · rcases hap.1.1 with hno | hno
        · rcases h0' with h | h | h <;> simp [h] at hno
        · rcases h3' with h | h | h <;> simp [h] at hno
      · rcases hap.1.2 with hno | hno
        · rcases h0' with h | h | h <;> simp [h] at hno
        · rcases h3' with h | h | h <;> simp [h] at hno
      · rcases hap.2 with hno | hno
        · rcases h0' with h | h | h <;> simp [h] at hno
        · rcases h3' with h | h | h <;> simp [h] at hno

def fin13List : List Nat := [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]

def pairs169 : List (Nat × Nat) :=
  fin13List.flatMap (fun a => fin13List.map (fun c => (a, c)))

theorem pairs169_length : pairs169.length = 169 := rfl

theorem pairs169_bounds : ∀ p ∈ pairs169, p.1 < 13 ∧ p.2 < 13 := by
  have h : pairs169.all (fun p => decide (p.1 < 13) && decide (p.2 < 13)) = true := rfl
  intro p hp
  have hp' := List.all_eq_true.mp h p hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hp'
  exact hp'

def checkPairsNodup : List (Nat × Nat) → Bool
  | [] => true
  | p :: ps => ps.all (fun q => (p.1 != q.1) || (p.2 != q.2)) && checkPairsNodup ps

theorem pairs169_nodup_check : checkPairsNodup pairs169 = true := rfl

theorem pairs169_nodup : pairs169.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) := by
  have go : ∀ L : List (Nat × Nat), checkPairsNodup L = true →
      L.Pairwise (fun p1 p2 => p1.1 ≠ p2.1 ∨ p1.2 ≠ p2.2) := by
    intro L
    induction L with
    | nil => intro _; exact List.Pairwise.nil
    | cons p ps ih =>
      intro hc
      simp only [checkPairsNodup, Bool.and_eq_true] at hc
      rw [List.pairwise_cons]
      refine ⟨fun q hq => ?_, ih hc.2⟩
      have hne := List.all_eq_true.mp hc.1 q hq
      simp only [Bool.or_eq_true, bne_iff_ne] at hne
      exact hne
  exact go pairs169 pairs169_nodup_check

def fiber13 (s : Syn13) : List (Fin 6 → Fin 13) :=
  pairs169.map (fun p => mkWord13 s p.1 p.2)

theorem fiber13_length (s : Syn13) : (fiber13 s).length = 169 := by
  simp [fiber13, pairs169_length]

theorem fiber13_indep {s : Syn13} (hs : validSyn13 s = true) :
    PairwiseApart (powConf 13 6) (fiber13 s) := by
  unfold fiber13 PairwiseApart
  rw [List.pairwise_map]
  have hb := pairs169_bounds
  have hn := pairs169_nodup
  generalize pairs169 = L at hb hn ⊢
  induction L with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    rw [List.pairwise_cons] at hn ⊢
    refine ⟨fun q hq => ?_, ih (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hn.2⟩
    have hp := hb p (List.mem_cons_self ..)
    have hq' := hb q (List.mem_cons_of_mem _ hq)
    exact same_fiber_apart hs hp.1 hp.2 hq'.1 hq'.2 (hn.1 q hq)

theorem fiber13_cross {s t : Syn13}
    (hs : validSyn13 s = true) (ht : validSyn13 t = true) (hap : synApart13 s t = true) :
    CrossApart (powConf 13 6) (fiber13 s) (fiber13 t) := by
  intro x hx y hy
  rw [fiber13, List.mem_map] at hx hy
  rcases hx with ⟨p, hp, rfl⟩
  rcases hy with ⟨q, hq, rfl⟩
  have hpb := pairs169_bounds p hp
  have hqb := pairs169_bounds q hq
  exact synApart13_sound hs ht hpb.1 hpb.2 hqb.1 hqb.2 hap

def rawSyn13 (a : Nat) : List Syn13 :=
  match a with
  | 1 => [(0,0,0,5), (0,0,4,6), (0,0,9,0), (0,1,2,1), (0,2,8,2), (0,2,10,7), (0,3,1,3), (0,3,7,4), (0,3,12,3), (0,4,3,8), (0,4,8,0), (0,4,11,5), (0,5,1,1), (0,5,9,9), (0,5,11,9), (0,6,2,10), (0,6,7,2), (0,7,12,7), (0,8,5,8), (0,9,0,1), (0,9,5,6), (0,9,12,5), (0,10,4,10), (0,11,1,12), (0,11,3,12), (0,11,6,2), (0,11,11,7), (0,12,5,4), (1,0,2,6), (1,0,11,1), (1,1,5,11), (1,2,0,12), (1,3,4,0), (1,4,2,6), (1,4,10,1), (1,5,0,10), (1,6,3,2), (1,6,6,11), (1,6,8,7), (1,7,9,3), (1,7,11,3), (1,8,1,8), (1,8,2,4), (1,8,3,8), (1,8,7,9), (1,8,8,5), (1,8,10,5), (1,9,0,10), (1,10,2,10), (1,10,4,2), (1,10,7,7), (1,10,12,12), (1,12,0,8), (1,12,3,4), (1,12,5,0), (1,12,6,9), (2,0,0,2), (2,0,10,10), (2,0,11,6), (2,1,3,11), (2,1,6,7), (2,2,6,3), (2,3,5,5), (2,3,5,9), (2,3,12,8), (2,4,0,6), (2,4,4,7), (2,5,4,11), (2,6,10,8), (2,7,3,0), (2,7,6,5), (2,8,9,1), (2,9,9,10), (2,9,11,10), (2,10,2,2), (2,10,8,12), (2,10,10,12), (2,11,8,3), (2,11,12,4), (2,12,1,4), (2,12,4,9), (2,12,7,1), (2,12,7,5), (3,0,8,10), (3,0,12,11), (3,1,1,11), (3,1,4,3), (3,1,7,12), (3,1,8,8), (3,1,11,0), (3,3,1,9), (3,3,3,5), (3,3,6,1), (3,4,7,10), (3,4,12,2), (3,6,5,3), (3,6,12,0), (3,7,4,5), (3,7,5,1), (3,8,1,7), (3,8,3,7), (3,8,11,2), (3,10,6,12), (3,10,9,8), (3,12,2,9), (3,12,9,6), (4,1,2,3), (4,1,9,0), (4,2,8,4), (4,2,10,9), (4,2,12,5), (4,3,1,5), (4,3,3,10), (4,3,7,6), (4,3,8,2), (4,4,9,11), (4,4,11,7), (4,4,11,11), (4,5,1,3), (4,5,2,12), (4,5,8,0), (4,5,10,0), (4,6,7,4), (4,7,5,10), (4,7,12,9), (4,8,12,7), (4,9,0,3), (4,9,4,12), (4,9,5,8), (4,10,1,1), (4,10,6,4), (4,11,3,1), (4,11,5,6), (4,11,11,9), (4,12,9,2), (5,1,0,1), (5,1,5,0), (5,2,4,2), (5,3,10,3), (5,5,0,12), (5,5,3,4), (5,5,6,0), (5,5,8,9), (5,6,9,5), (5,6,11,5), (5,7,1,10), (5,7,2,6), (5,7,8,7), (5,8,7,11), (5,8,10,7), (5,9,0,12), (5,9,7,9), (5,10,4,4), (5,10,12,1), (5,11,0,10), (5,11,3,6), (5,11,5,2), (5,12,1,8), (5,12,3,8), (5,12,6,11), (5,12,11,3), (6,0,0,4), (6,0,3,0), (6,0,5,9), (6,1,6,5), (6,2,2,2), (6,2,5,7), (6,2,12,10), (6,3,0,8), (6,4,4,9), (6,6,2,2), (6,6,10,10), (6,7,3,11), (6,7,6,7), (6,8,9,12), (6,8,11,12), (6,9,2,0), (6,9,2,4), (6,9,8,1), (6,9,10,1), (6,10,8,5), (6,11,1,6), (6,11,4,11), (6,11,12,6), (6,12,12,8), (7,0,1,0), (7,0,7,1), (7,0,7,10), (7,0,12,0), (7,1,4,5), (7,1,10,6), (7,1,11,2), (7,2,1,11), (7,2,3,7), (7,2,6,3), (7,3,5,12), (7,3,7,12), (7,4,12,4), (7,5,0,2), (7,5,4,1), (7,5,5,5), (7,6,4,3), (7,7,1,9), (7,7,4,7), (7,7,10,4), (7,8,3,9), (7,9,6,1), (7,10,9,10), (7,10,10,6), (7,11,2,11), (7,11,8,8), (7,12,8,12), (7,12,10,8), (8,0,2,5), (8,0,9,2), (8,1,8,6), (8,2,1,7), (8,2,3,12), (8,2,7,8), (8,2,8,4), (8,2,12,7), (8,3,9,0), (8,3,11,9), (8,4,1,5), (8,4,2,1), (8,4,9,2), (8,4,11,0), (8,5,7,6), (8,6,12,11), (8,7,5,12), (8,7,12,9), (8,9,4,1), (8,10,1,3), (8,10,3,3), (8,10,11,11), (8,11,6,8), (8,11,9,4), (9,0,5,2), (9,1,0,3), (9,1,4,4), (9,1,9,11), (9,3,10,5), (9,4,0,1), (9,4,7,2), (9,5,3,6), (9,5,8,11), (9,5,9,7), (9,5,11,3), (9,6,1,12), (9,6,2,8), (9,6,11,7), (9,7,7,0), (9,7,8,9), (9,7,10,9), (9,8,0,1), (9,8,12,5), (9,9,5,6), (9,9,12,3), (9,10,0,12), (9,10,5,4), (9,11,1,10), (9,11,4,8), (9,11,6,0), (9,12,3,10), (9,12,11,5), (10,0,3,2), (10,0,6,7), (10,1,2,4), (10,1,11,12), (10,2,0,10), (10,2,5,9), (10,3,4,11), (10,5,2,4), (10,5,10,12), (10,6,3,0), (10,6,6,9), (10,6,8,5), (10,7,9,1), (10,8,1,6), (10,8,2,2), (10,8,8,3), (10,8,11,1), (10,9,3,6), (10,9,7,7), (10,9,10,3), (10,10,2,8), (10,10,7,5), (10,11,4,0), (10,11,12,10), (10,12,0,6), (10,12,5,11), (11,0,4,7), (11,0,7,12), (11,0,11,4), (11,1,0,0), (11,1,6,5), (11,1,10,8), (11,2,3,9), (11,2,6,1), (11,3,12,6), (11,4,5,3), (11,4,5,7), (11,5,0,4), (11,5,4,5), (11,6,4,9), (11,7,1,11), (11,7,3,11), (11,7,10,6), (11,8,6,3), (11,9,9,8), (11,9,9,12), (11,10,2,0), (11,10,11,8), (11,11,8,1), (11,11,8,10), (11,11,10,10), (11,12,1,2), (11,12,7,3), (11,12,12,2), (12,0,2,7), (12,0,8,8), (12,0,9,4), (12,1,1,9), (12,1,12,9), (12,2,4,1), (12,2,7,10), (12,2,8,6), (12,2,11,11), (12,3,10,2), (12,4,1,7), (12,4,3,3), (12,4,6,12), (12,4,7,8), (12,4,9,4), (12,5,12,0), (12,6,5,1), (12,6,12,11), (12,8,4,3), (12,8,5,12), (12,9,1,5), (12,9,3,5), (12,9,11,0), (12,10,6,10), (12,11,9,6)]
  | 3 => [(0,2,9,11), (0,6,8,11), (0,6,10,11), (3,2,10,4), (3,11,10,4), (5,3,2,8), (8,4,6,10), (8,8,5,10), (9,9,7,11), (10,6,0,8), (10,10,0,8)]
  | 5 => [(0,7,0,3), (2,2,2,0), (2,6,1,0), (3,3,9,6), (6,7,8,3), (6,11,7,3), (6,12,10,12), (7,6,6,3), (11,5,6,5)]
  | 9 => [(0,0,4,8), (0,0,7,0), (0,0,11,5), (0,1,1,1), (0,1,3,10), (0,1,6,6), (0,1,10,9), (0,2,5,2), (0,2,7,2), (0,3,12,7), (0,4,4,4), (0,4,5,8), (0,5,0,5), (0,5,4,6), (0,6,4,10), (0,7,1,12), (0,7,3,12), (0,7,10,7), (0,8,6,4), (0,9,9,0), (0,10,2,1), (0,10,10,9), (0,11,8,2), (0,11,8,11), (0,11,10,11), (0,12,1,3), (0,12,7,4), (0,12,12,3), (1,0,8,9), (1,0,9,5), (1,1,1,10), (1,1,12,10), (1,2,3,2), (1,2,7,11), (1,2,8,7), (1,2,11,12), (1,3,1,8), (1,3,9,3), (1,3,11,3), (1,4,2,4), (1,4,6,0), (1,4,7,9), (1,4,9,5), (1,5,12,1), (1,6,5,2), (1,6,12,12), (1,8,4,4), (1,8,5,0), (1,9,1,6), (1,9,3,6), (1,9,11,1), (1,10,6,11), (1,11,9,7), (1,12,2,8), (2,0,0,6), (2,0,4,7), (2,0,9,1), (2,2,9,12), (2,2,10,8), (2,3,0,4), (2,3,7,5), (2,4,3,9), (2,4,8,1), (2,4,11,6), (2,5,1,2), (2,5,2,11), (2,5,9,10), (2,5,11,10), (2,6,7,3), (2,6,8,12), (2,6,10,12), (2,7,12,8), (2,8,5,9), (2,9,0,2), (2,9,5,7), (2,9,12,6), (2,10,4,11), (2,10,6,3), (2,11,1,0), (2,11,3,0), (2,11,11,8), (2,12,5,5), (3,0,2,7), (3,0,11,2), (3,1,5,12), (3,2,0,0), (3,3,4,1), (3,4,2,7), (3,4,10,2), (3,5,0,11), (3,6,3,3), (3,6,6,12), (3,6,8,8), (3,7,1,9), (3,7,9,4), (3,7,11,4), (3,8,2,5), (3,8,7,10), (3,8,8,6), (3,8,10,6), (3,9,0,11), (3,10,4,3), (3,10,7,8), (3,10,12,0), (3,11,0,9), (3,12,3,5), (3,12,5,1), (3,12,6,10), (4,0,0,3), (4,0,10,11), (4,0,11,7), (4,1,3,12), (4,1,6,4), (4,1,6,8), (4,2,2,1), (4,2,12,9), (4,3,5,6), (4,3,5,10), (4,4,0,7), (4,4,4,8), (4,5,4,12), (4,6,1,1), (4,6,10,9), (4,7,3,1), (4,7,6,6), (4,8,3,10), (4,8,9,2), (4,9,2,12), (4,9,9,11), (4,9,11,11), (4,10,2,3), (4,10,8,0), (4,10,10,0), (4,11,8,4), (4,11,12,5), (4,12,1,5), (4,12,4,10), (4,12,7,2), (4,12,7,6), (5,0,1,12), (5,0,8,11), (5,0,12,12), (5,1,4,4), (5,1,7,0), (5,1,8,9), (5,1,11,1), (5,2,10,5), (5,3,1,10), (5,3,3,6), (5,3,6,2), (5,4,7,11), (5,4,12,3), (5,5,5,4), (5,6,12,1), (5,7,4,6), (5,7,5,2), (5,8,1,8), (5,8,3,8), (5,8,11,3), (5,10,6,0), (5,10,9,9), (5,11,10,5), (5,12,2,10), (5,12,9,7), (6,0,4,9), (6,1,2,4), (6,1,9,1), (6,1,10,10), (6,2,8,5), (6,2,12,6), (6,3,1,6), (6,3,3,11), (6,3,7,7), (6,3,8,3), (6,4,9,12), (6,4,11,8), (6,4,11,12), (6,5,1,4), (6,5,2,0), (6,5,8,1), (6,5,10,1), (6,6,7,5), (6,6,12,10), (6,7,5,11), (6,8,12,8), (6,9,0,4), (6,9,4,0), (6,9,5,9), (6,10,1,2), (6,10,6,5), (6,10,11,10), (6,11,3,2), (6,11,5,7), (6,12,0,8), (6,12,9,3), (7,1,0,2), (7,1,5,1), (7,2,4,3), (7,3,10,4), (7,4,0,0), (7,5,3,5), (7,5,6,1), (7,5,8,10), (7,6,9,6), (7,6,11,6), (7,7,1,11), (7,7,2,7), (7,7,8,8), (7,8,0,0), (7,8,7,12), (7,8,10,8), (7,9,4,5), (7,9,7,10), (7,10,12,2), (7,11,0,11), (7,11,3,7), (7,11,5,3), (7,12,2,9), (7,12,6,12), (7,12,11,4), (8,0,0,5), (8,0,3,1), (8,0,6,10), (8,1,6,6), (8,2,2,3), (8,2,5,8), (8,2,12,11), (8,3,0,9), (8,3,5,12), (8,4,4,10), (8,5,4,1), (8,5,10,11), (8,6,1,3), (8,6,3,3), (8,7,3,12), (8,7,6,8), (8,7,7,4), (8,7,9,4), (8,8,9,0), (8,8,11,0), (8,9,2,1), (8,9,2,5), (8,9,8,2), (8,9,10,2), (8,10,8,6), (8,11,1,7), (8,11,4,12), (8,11,7,4), (8,11,7,8), (8,11,12,7), (8,12,11,9), (9,0,1,1), (9,0,4,6), (9,0,7,2), (9,0,8,11), (9,1,10,7), (9,1,11,3), (9,2,1,12), (9,2,3,8), (9,2,6,4), (9,3,7,0), (9,4,12,5), (9,5,5,6), (9,5,12,3), (9,6,4,8), (9,6,5,4), (9,7,1,10), (9,8,3,10), (9,8,11,5), (9,9,6,2), (9,9,9,11), (9,10,10,7), (9,11,2,12), (9,12,8,0), (9,12,9,9), (9,12,12,1), (10,0,2,6), (10,0,9,3), (10,1,8,7), (10,1,10,12), (10,2,1,8), (10,2,3,0), (10,2,7,9), (10,2,8,5), (10,2,12,8), (10,3,9,1), (10,3,11,10), (10,4,1,6), (10,4,2,2), (10,4,6,11), (10,4,8,3), (10,4,11,1), (10,5,7,7), (10,5,10,3), (10,6,12,12), (10,7,5,0), (10,7,12,10), (10,8,0,6), (10,8,5,11), (10,9,4,2), (10,9,6,7), (10,10,1,4), (10,10,3,4), (10,10,11,12), (10,11,5,9), (10,11,9,5), (11,0,5,3), (11,1,0,4), (11,1,4,5), (11,3,10,6), (11,4,0,2), (11,4,3,7), (11,4,6,3), (11,4,8,12), (11,5,9,8), (11,6,1,0), (11,6,2,9), (11,6,11,8), (11,7,7,1), (11,7,8,10), (11,7,10,10), (11,8,0,2), (11,9,4,7), (11,9,12,4), (11,10,0,0), (11,10,3,9), (11,10,5,5), (11,11,1,11), (11,11,6,1), (11,12,3,11), (11,12,11,6), (12,0,3,3), (12,0,6,8), (12,1,2,5), (12,1,12,0), (12,2,0,11), (12,2,5,10), (12,3,4,12), (12,5,2,5), (12,5,10,0), (12,6,0,9), (12,6,3,1), (12,6,6,10), (12,6,8,6), (12,7,9,2), (12,8,2,3), (12,8,2,7), (12,8,8,4), (12,8,11,2), (12,9,8,8), (12,9,10,4), (12,10,1,9), (12,10,7,6), (12,10,12,9), (12,11,4,1), (12,11,12,11), (12,12,0,7), (12,12,5,12)]
  | 17 => [(1,12,10,3), (6,5,6,9), (7,3,2,9), (8,7,0,7), (11,3,9,10), (11,9,7,12)]
  | 23 => [(0,3,2,12), (0,5,6,6), (2,7,0,4), (4,8,7,2), (5,3,9,7), (8,12,10,0)]
  | 39 => [(0,8,7,0), (4,5,6,8), (6,7,0,6), (9,3,2,10), (9,3,9,9), (12,12,10,2)]
  | 49 => [(2,5,6,7), (2,8,7,1), (4,7,0,5), (7,3,9,8), (10,12,10,1), (11,3,2,11)]
  | 57 => [(0,8,7,0), (4,5,6,8), (6,7,0,6), (9,3,2,10), (9,3,9,9), (12,12,10,2)]
  | _ => []

def w0_c13 (a : Ty) : Nat :=
  match a.val with
  | 1 => 58136
  | 3 => 1859
  | 5 => 1521
  | 9 => 60502
  | 17 => 1014
  | 23 => 1014
  | 39 => 1014
  | 49 => 1014
  | 57 => 1014
  | _ => 0

def activeTys13 : List Nat := [1, 3, 5, 9, 17, 23, 39, 49, 57]

def checkInside13 : List Syn13 → Bool
  | [] => true
  | s :: ss => ss.all (fun t => synApart13 s t) && checkInside13 ss

def checkCross13 (L1 L2 : List Syn13) : Bool :=
  L1.all (fun s => L2.all (fun t => synApart13 s t))

def checkBase13All : Bool :=
  activeTys13.all (fun a =>
    (rawSyn13 a).all validSyn13 &&
    checkInside13 (rawSyn13 a) &&
    activeTys13.all (fun b =>
      !(typedSepNat a b) || checkCross13 (rawSyn13 a) (rawSyn13 b)))

theorem checkBase13All_true : checkBase13All = true := rfl

theorem rawSyn13_nonempty_mem (a : Ty) (h : rawSyn13 a.val ≠ []) : a.val ∈ activeTys13 := by
  have hk := checkAll58_sound (p := fun k => (rawSyn13 k).isEmpty || activeTys13.contains k) rfl a
  simp only [Bool.or_eq_true] at hk
  rcases hk with hemp | hmem
  · cases hlist : rawSyn13 a.val with
    | nil => exact False.elim (h hlist)
    | cons _ _ => simp [hlist] at hemp
  · exact List.contains_iff_mem.mp hmem

theorem valid_rawSyn13 (a : Ty) : ∀ s ∈ rawSyn13 a.val, validSyn13 s = true := by
  by_cases hne : rawSyn13 a.val = []
  · intro s hs; rw [hne] at hs; cases hs
  · have ha := rawSyn13_nonempty_mem a hne
    have hall := List.all_eq_true.mp checkBase13All_true a.val ha
    simp only [Bool.and_eq_true] at hall
    exact List.all_eq_true.mp hall.1.1

theorem pairwiseApart_of_checkInside13 : ∀ (L : List Syn13),
    (∀ s ∈ L, validSyn13 s = true) → checkInside13 L = true →
    PairwiseApart (powConf 13 6) (L.flatMap fiber13) := by
  intro L hv hin
  apply pairwise_flatMap_cross (fun s hs => fiber13_indep (hv s hs))
  induction L with
  | nil => exact List.Pairwise.nil
  | cons s tl ih =>
    simp only [checkInside13, Bool.and_eq_true] at hin
    rw [List.pairwise_cons]
    refine ⟨fun t ht => ?_, ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hin.2⟩
    exact fiber13_cross (hv s (List.mem_cons_self ..)) (hv t (List.mem_cons_of_mem _ ht))
      (List.all_eq_true.mp hin.1 t ht)

theorem length_flatMap_fiber13 (L : List Syn13) : (L.flatMap fiber13).length = 169 * L.length := by
  induction L with
  | nil => simp
  | cons s tl ih =>
    rw [List.flatMap_cons, List.length_append, fiber13_length, ih, List.length_cons, Nat.mul_succ, Nat.add_comm]

def baseC13 : Realisation 13 6 where
  cell a := (rawSyn13 a.val).flatMap fiber13
  hindep a := by
    by_cases hne : rawSyn13 a.val = []
    · simp [hne, PairwiseApart]
    · have ha := rawSyn13_nonempty_mem a hne
      have hall := List.all_eq_true.mp checkBase13All_true a.val ha
      simp only [Bool.and_eq_true] at hall
      exact pairwiseApart_of_checkInside13 (rawSyn13 a.val) (valid_rawSyn13 a) hall.1.2
  hsep a b hab := by
    intro x hx y hy
    rw [List.mem_flatMap] at hx hy
    rcases hx with ⟨s, hs, hxf⟩
    rcases hy with ⟨t, ht, hyf⟩
    have hnea : rawSyn13 a.val ≠ [] := fun he => by rw [he] at hs; cases hs
    have hneb : rawSyn13 b.val ≠ [] := fun he => by rw [he] at ht; cases ht
    have ha := rawSyn13_nonempty_mem a hnea
    have hb := rawSyn13_nonempty_mem b hneb
    have h1 := List.all_eq_true.mp checkBase13All_true a.val ha
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 b.val hb
    have hsep_nat : typedSepNat a.val b.val = true := hab
    simp only [hsep_nat, Bool.not_true, Bool.false_or] at h2
    have hap := List.all_eq_true.mp (List.all_eq_true.mp h2 s hs) t ht
    exact fiber13_cross (valid_rawSyn13 a s hs) (valid_rawSyn13 b t ht) hap x hxf y hyf

theorem baseC13_weights : ∀ a : Ty, (baseC13.cell a).length = w0_c13 a := by
  intro a
  change ((rawSyn13 a.val).flatMap fiber13).length = w0_c13 a
  rw [length_flatMap_fiber13]
  have h : ∀ k : Ty, 169 * (rawSyn13 k.val).length = w0_c13 k := by
    apply checkVec58Eq_sound
    rfl
  exact h a

theorem baseC13_real : HasRealisation 13 6 w0_c13 :=
  ⟨baseC13, baseC13_weights⟩

end C11C13.BaseC13
