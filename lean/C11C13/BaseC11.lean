/-
  Pure Lean 4.36.0 (Zero-Mathlib, Zero-native_decide) Physical Base Realisation
  for C_11^⊠3 (BPZ 148-word / 58-type partition, 9 active base cells).
-/
import C11C13.Ty58

set_option autoImplicit false
set_option maxRecDepth 4000000

namespace C11C13.BaseC11

abbrev Word11 := Nat × Nat × Nat

def mkWord11 (t : Word11) : Fin 3 → Fin 11 :=
  fun i => match i.val with
  | 0 => ⟨t.1 % 11, Nat.mod_lt _ (by omega)⟩
  | 1 => ⟨t.2.1 % 11, Nat.mod_lt _ (by omega)⟩
  | _ => ⟨t.2.2 % 11, Nat.mod_lt _ (by omega)⟩

def apart11Coord (x y : Nat) : Bool :=
  let d := if x >= y then x - y else y - x
  decide (2 ≤ d) && decide (d ≤ 9)

def apart11 (u v : Word11) : Bool :=
  apart11Coord u.1 v.1 || apart11Coord u.2.1 v.2.1 || apart11Coord u.2.2 v.2.2

def valid11 (u : Word11) : Bool :=
  decide (u.1 < 11) && decide (u.2.1 < 11) && decide (u.2.2 < 11)

theorem apart11Coord_sound {x y : Nat} (hx : x < 11) (hy : y < 11)
    (h : apart11Coord x y = true) :
    ¬ cycConf 11 ⟨x % 11, Nat.mod_lt _ (by omega)⟩ ⟨y % 11, Nat.mod_lt _ (by omega)⟩ := by
  unfold apart11Coord at h
  dsimp only at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  intro hc
  simp only [cycConf, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at hc
  split at h <;> omega

theorem apart11_sound {u v : Word11}
    (hu : valid11 u = true) (hv : valid11 v = true) (h : apart11 u v = true) :
    ¬ powConf 11 3 (mkWord11 u) (mkWord11 v) := by
  simp only [valid11, Bool.and_eq_true, decide_eq_true_eq] at hu hv
  simp only [apart11, Bool.or_eq_true] at h
  intro hc
  rcases h with (h0 | h1) | h2
  · have hc0 := hc ⟨0, by omega⟩
    dsimp only [mkWord11] at hc0
    exact apart11Coord_sound hu.1.1 hv.1.1 h0 hc0
  · have hc1 := hc ⟨1, by omega⟩
    dsimp only [mkWord11] at hc1
    exact apart11Coord_sound hu.1.2 hv.1.2 h1 hc1
  · have hc2 := hc ⟨2, by omega⟩
    dsimp only [mkWord11] at hc2
    exact apart11Coord_sound hu.2 hv.2 h2 hc2

def rawCell11 (a : Nat) : List Word11 :=
  match a with
  | 1 => [(0,0,7), (0,1,0), (0,2,4), (0,2,6), (0,3,10), (0,4,3), (0,4,5), (0,6,3), (0,7,9), (0,8,2), (0,9,8), (0,10,1), (1,0,9), (1,1,2), (1,2,8), (1,3,1), (1,6,5), (1,7,0), (1,8,4), (1,8,6), (1,9,10), (1,10,3), (2,0,0), (2,2,10), (2,3,3), (2,3,5), (2,4,9), (2,5,3), (2,6,9), (2,7,2), (2,8,8), (2,9,1), (2,10,7), (3,0,2), (3,1,8), (3,2,1), (3,3,7), (3,4,0), (3,5,5), (3,5,7), (3,6,0), (3,7,4), (3,7,6), (3,8,10), (3,9,3), (3,10,9), (4,0,4), (4,0,6), (4,1,10), (4,2,3), (4,2,5), (4,3,9), (4,4,2), (4,5,9), (4,6,2), (4,7,8), (4,8,1), (4,9,5), (4,9,7), (4,10,0), (5,0,8), (5,1,1), (5,2,7), (5,4,4), (5,4,6), (5,5,0), (5,6,4), (5,6,6), (5,7,10), (5,8,3), (5,10,2), (6,0,6), (6,1,3), (6,2,5), (6,3,2), (6,5,2), (6,5,8), (6,7,1), (6,7,8), (6,8,5), (6,9,7), (6,10,4), (7,0,8), (7,1,1), (7,2,7), (7,4,4), (7,4,6), (7,5,10), (7,6,4), (7,6,6), (7,7,10), (7,8,3), (7,10,2), (8,0,10), (8,1,3), (8,2,9), (8,3,2), (8,4,8), (8,5,1), (8,6,8), (8,7,1), (8,8,5), (8,8,7), (8,9,0), (9,0,1), (9,1,7), (9,2,0), (9,3,4), (9,3,6), (9,4,10), (9,5,3), (9,5,5), (9,6,10), (9,7,3), (9,8,9), (9,9,2), (9,10,8), (10,0,3), (10,1,9), (10,2,2), (10,3,8), (10,7,5), (10,7,7), (10,8,0), (10,9,4), (10,9,6), (10,10,10)]
  | 3 => [(1,4,7), (1,6,7), (2,1,4), (2,1,6), (2,10,5), (5,3,0), (6,3,9), (7,3,0), (10,5,7)]
  | 5 => [(1,5,1), (5,9,9), (6,9,0), (7,9,9), (8,1,5), (8,10,4), (8,10,6), (10,4,1), (10,6,1)]
  | 9 => [(0,0,10), (0,1,8), (0,2,6), (0,3,4), (0,4,2), (0,6,6), (0,7,4), (0,8,2), (0,9,0), (0,9,9), (0,10,7), (1,0,1), (1,1,3), (1,2,1), (1,3,8), (1,3,10), (1,4,6), (1,5,4), (1,6,2), (1,7,0), (1,7,9), (1,8,7), (1,9,5), (1,10,3), (2,1,8), (2,1,10), (2,2,6), (2,3,4), (2,4,2), (2,5,0), (2,5,9), (2,6,7), (2,7,5), (2,8,3), (2,9,1), (2,10,8), (2,10,10), (3,0,2), (3,0,6), (3,1,4), (3,2,2), (3,3,0), (3,3,9), (3,4,7), (3,5,5), (3,6,3), (3,7,1), (3,8,8), (3,8,10), (3,9,6), (3,10,4), (4,1,0), (4,1,9), (4,2,7), (4,3,5), (4,4,3), (4,5,1), (4,6,8), (4,6,10), (4,7,6), (4,8,4), (4,9,2), (4,10,0), (4,10,9), (5,0,3), (5,0,7), (5,1,5), (5,2,3), (5,3,1), (5,4,8), (5,4,10), (5,5,6), (5,6,4), (5,7,2), (5,8,0), (5,8,9), (5,9,7), (5,10,5), (6,1,1), (6,2,8), (6,3,6), (6,4,4), (6,5,2), (6,6,0), (6,6,9), (6,7,7), (6,8,5), (6,9,3), (6,10,1), (7,0,4), (7,0,8), (7,1,6), (7,2,4), (7,3,2), (7,4,0), (7,4,9), (7,5,7), (7,6,5), (7,7,3), (7,8,1), (7,8,10), (7,9,8), (7,10,6), (8,0,0), (8,1,2), (8,2,0), (8,2,9), (8,3,7), (8,4,5), (8,5,3), (8,6,1), (8,6,10), (8,7,8), (8,8,6), (8,9,4), (8,10,2), (9,0,9), (9,1,7), (9,2,5), (9,3,3), (9,4,1), (9,4,10), (9,5,8), (9,6,6), (9,7,4), (9,8,2), (9,9,0), (9,9,9), (9,10,7), (10,0,1), (10,1,3), (10,2,1), (10,2,10), (10,3,8), (10,4,6), (10,5,4), (10,6,2), (10,7,0), (10,7,9), (10,8,7), (10,9,5), (10,10,3)]
  | 17 => [(0,5,8), (1,0,5), (6,2,10)]
  | 23 => [(0,5,0), (6,10,10), (9,0,5)]
  | 39 => [(0,0,5), (0,5,9), (6,1,10)]
  | 49 => [(0,5,10), (6,0,10), (10,0,5)]
  | 57 => [(0,0,5), (0,5,9), (6,1,10)]
  | _ => []

def w0_c11 (a : Ty) : Nat :=
  match a.val with
  | 1 => 127
  | 3 => 9
  | 5 => 9
  | 9 => 142
  | 17 => 3
  | 23 => 3
  | 39 => 3
  | 49 => 3
  | 57 => 3
  | _ => 0

def activeTys : List Nat := [1, 3, 5, 9, 17, 23, 39, 49, 57]

def checkInside11 : List Word11 → Bool
  | [] => true
  | u :: us => us.all (fun v => apart11 u v) && checkInside11 us

def checkCross11 (L1 L2 : List Word11) : Bool :=
  L1.all (fun u => L2.all (fun v => apart11 u v))

def checkBase11All : Bool :=
  activeTys.all (fun a =>
    (rawCell11 a).all valid11 &&
    checkInside11 (rawCell11 a) &&
    activeTys.all (fun b =>
      !(typedSepNat a b) || checkCross11 (rawCell11 a) (rawCell11 b)))

theorem checkBase11All_true : checkBase11All = true := rfl

theorem rawCell11_nonempty_mem (a : Ty) (h : rawCell11 a.val ≠ []) : a.val ∈ activeTys := by
  have hk := checkAll58_sound (p := fun k => (rawCell11 k).isEmpty || activeTys.contains k) rfl a
  simp only [Bool.or_eq_true] at hk
  rcases hk with hemp | hmem
  · cases hlist : rawCell11 a.val with
    | nil => exact False.elim (h hlist)
    | cons _ _ => simp [hlist] at hemp
  · exact List.contains_iff_mem.mp hmem

theorem valid_rawCell11 (a : Ty) : ∀ u ∈ rawCell11 a.val, valid11 u = true := by
  by_cases hne : rawCell11 a.val = []
  · intro u hu; rw [hne] at hu; cases hu
  · have ha := rawCell11_nonempty_mem a hne
    have hall := List.all_eq_true.mp checkBase11All_true a.val ha
    simp only [Bool.and_eq_true] at hall
    exact List.all_eq_true.mp hall.1.1

theorem pairwiseApart_of_checkInside11 : ∀ (L : List Word11),
    (∀ u ∈ L, valid11 u = true) → checkInside11 L = true →
    PairwiseApart (powConf 11 3) (L.map mkWord11) := by
  intro L
  induction L with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons u tl ih =>
    intro hv hin
    simp only [checkInside11, Bool.and_eq_true] at hin
    rw [List.map_cons, PairwiseApart, List.pairwise_cons]
    refine ⟨?_, ih (fun x hx => hv x (List.mem_cons_of_mem _ hx)) hin.2⟩
    intro w hw
    rw [List.mem_map] at hw
    rcases hw with ⟨v, hvmem, rfl⟩
    exact apart11_sound (hv u (List.mem_cons_self ..)) (hv v (List.mem_cons_of_mem _ hvmem))
      (List.all_eq_true.mp hin.1 v hvmem)

def baseC11 : Realisation 11 3 where
  cell a := (rawCell11 a.val).map mkWord11
  hindep a := by
    by_cases hne : rawCell11 a.val = []
    · simp [hne, PairwiseApart]
    · have ha := rawCell11_nonempty_mem a hne
      have hall := List.all_eq_true.mp checkBase11All_true a.val ha
      simp only [Bool.and_eq_true] at hall
      exact pairwiseApart_of_checkInside11 (rawCell11 a.val) (valid_rawCell11 a) hall.1.2
  hsep a b hab := by
    intro x hx y hy
    rw [List.mem_map] at hx hy
    rcases hx with ⟨u, hu, rfl⟩
    rcases hy with ⟨v, hv, rfl⟩
    have hnea : rawCell11 a.val ≠ [] := fun he => by rw [he] at hu; cases hu
    have hneb : rawCell11 b.val ≠ [] := fun he => by rw [he] at hv; cases hv
    have ha := rawCell11_nonempty_mem a hnea
    have hb := rawCell11_nonempty_mem b hneb
    have h1 := List.all_eq_true.mp checkBase11All_true a.val ha
    simp only [Bool.and_eq_true] at h1
    have h2 := List.all_eq_true.mp h1.2 b.val hb
    have hsep_nat : typedSepNat a.val b.val = true := hab
    simp only [hsep_nat, Bool.not_true, Bool.false_or] at h2
    have hap := List.all_eq_true.mp (List.all_eq_true.mp h2 u hu) v hv
    exact apart11_sound (valid_rawCell11 a u hu) (valid_rawCell11 b v hv) hap

theorem baseC11_weights : ∀ a : Ty, (baseC11.cell a).length = w0_c11 a := by
  apply checkVec58Eq_sound
  rfl

theorem baseC11_real : HasRealisation 11 3 w0_c11 :=
  ⟨baseC11, baseC11_weights⟩

end C11C13.BaseC11
