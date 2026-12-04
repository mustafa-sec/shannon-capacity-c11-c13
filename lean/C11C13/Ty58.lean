/-
  Pure Lean 4.36.0 (Zero-Mathlib, Zero-native_decide) Core Library for
  58-Type Port Realisations on Odd-Cycle Strong Powers C_n^⊠d.
-/

set_option autoImplicit false
set_option exponentiation.threshold 20000

namespace C11C13

/-! ### 1. Physical Odd-Cycle Strong Power C_n^⊠d -/

/-- Closed-neighborhood conflict on the odd cycle C_n: x and y are equal or adjacent mod n. -/
def cycConf (n : Nat) (x y : Fin n) : Prop :=
  (x.val + 1) % n = y.val ∨ (y.val + 1) % n = x.val ∨ x.val = y.val

theorem cycConf_refl (n : Nat) (x : Fin n) : cycConf n x x :=
  Or.inr (Or.inr rfl)

theorem cycConf_symm {n : Nat} {x y : Fin n} (h : cycConf n x y) : cycConf n y x := by
  rcases h with h | h | h
  · exact Or.inr (Or.inl h)
  · exact Or.inl h
  · exact Or.inr (Or.inr h.symm)

/-- Strong graph power conflict on C_n^⊠d: two d-tuples conflict iff every coordinate conflicts. -/
def powConf (n d : Nat) (u v : Fin d → Fin n) : Prop :=
  ∀ i : Fin d, cycConf n (u i) (v i)

theorem powConf_refl (n d : Nat) (u : Fin d → Fin n) : powConf n d u u :=
  fun _ => cycConf_refl n _

theorem powConf_symm {n d : Nat} {u v : Fin d → Fin n} (h : powConf n d u v) : powConf n d v u :=
  fun i => cycConf_symm (h i)

/-- Concrete finite independent set in C_n^⊠d: duplicate-free list of mutually non-adjacent tuples. -/
structure IndepSet (n d : Nat) where
  words : List (Fin d → Fin n)
  nodup : words.Nodup
  indep : ∀ x ∈ words, ∀ y ∈ words, x ≠ y → ¬ powConf n d x y

/-! ### 2. PairwiseApart & CrossApart Combinators -/

def PairwiseApart {α : Type} (R : α → α → Prop) (L : List α) : Prop :=
  L.Pairwise (fun x y => ¬ R x y)

def CrossApart {α : Type} (R : α → α → Prop) (L1 L2 : List α) : Prop :=
  ∀ x ∈ L1, ∀ y ∈ L2, ¬ R x y

theorem PairwiseApart.toNodup {α : Type} {R : α → α → Prop}
    (hrefl : ∀ x, R x x) {L : List α} (h : PairwiseApart R L) : L.Nodup :=
  List.Pairwise.imp (fun {x y} hnr heq => by subst heq; exact hnr (hrefl x)) h

theorem pairwise_to_ne {α : Type} {P : α → α → Prop}
    (hsym : ∀ x y, P x y → P y x) {L : List α} (h : L.Pairwise P) :
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y → P x y := by
  induction L with
  | nil => intro x hx; cases hx
  | cons a t ih =>
    rw [List.pairwise_cons] at h
    rcases h with ⟨ha, ht⟩
    intro x hx y hy hne
    rw [List.mem_cons] at hx hy
    rcases hx with rfl | hx <;> rcases hy with rfl | hy
    · exact False.elim (hne rfl)
    · exact ha y hy
    · exact hsym y x (ha x hx)
    · exact ih ht x hx y hy hne

theorem PairwiseApart.toIndep {α : Type} {R : α → α → Prop}
    (hsym : ∀ x y, R x y → R y x) {L : List α} (h : PairwiseApart R L) :
    ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ R x y :=
  pairwise_to_ne (fun _ _ hnr hr => hnr (hsym _ _ hr)) h

def IndepSet.ofPairwiseApart {n d : Nat} (L : List (Fin d → Fin n))
    (h : PairwiseApart (powConf n d) L) : IndepSet n d where
  words := L
  nodup := PairwiseApart.toNodup (powConf_refl n d) h
  indep := PairwiseApart.toIndep (fun _ _ hc => powConf_symm hc) h

theorem pairwiseApart_append {α : Type} {R : α → α → Prop} {L1 L2 : List α}
    (h1 : PairwiseApart R L1) (h2 : PairwiseApart R L2)
    (hc : CrossApart R L1 L2) : PairwiseApart R (L1 ++ L2) := by
  rw [PairwiseApart, List.pairwise_append]
  exact ⟨h1, h2, fun x hx y hy => hc x hx y hy⟩

theorem pairwiseApart_flatten {α : Type} {R : α → α → Prop} {Ls : List (List α)}
    (heach : ∀ L ∈ Ls, PairwiseApart R L)
    (hcross : Ls.Pairwise (CrossApart R)) :
    PairwiseApart R Ls.flatten := by
  induction Ls with
  | nil => exact List.Pairwise.nil
  | cons hd tl ih =>
    rw [List.flatten_cons]
    rw [List.pairwise_cons] at hcross
    have hhd : PairwiseApart R hd := heach hd (List.mem_cons_self ..)
    have htl : PairwiseApart R tl.flatten :=
      ih (fun L hL => heach L (List.mem_cons_of_mem _ hL)) hcross.2
    apply pairwiseApart_append hhd htl
    intro x hx y hy
    rw [List.mem_flatten] at hy
    rcases hy with ⟨L, hL, hyL⟩
    exact hcross.1 L hL x hx y hyL

theorem crossApart_flatten_left {α : Type} {R : α → α → Prop} {Ls : List (List α)} {M : List α}
    (h : ∀ L ∈ Ls, CrossApart R L M) : CrossApart R Ls.flatten M := by
  intro x hx y hy
  rw [List.mem_flatten] at hx
  rcases hx with ⟨L, hL, hxL⟩
  exact h L hL x hxL y hy

theorem crossApart_flatten_right {α : Type} {R : α → α → Prop} {L : List α} {Ms : List (List α)}
    (h : ∀ M ∈ Ms, CrossApart R L M) : CrossApart R L Ms.flatten := by
  intro x hx y hy
  rw [List.mem_flatten] at hy
  rcases hy with ⟨M, hM, hyM⟩
  exact h M hM x hx y hyM

theorem pairwise_flatMap_cross {α β : Type} {P : β → β → Prop}
    {L : List α} {f : α → List β}
    (heach : ∀ a ∈ L, (f a).Pairwise P)
    (hcross : L.Pairwise (fun a1 a2 => ∀ x ∈ f a1, ∀ y ∈ f a2, P x y)) :
    (L.flatMap f).Pairwise P := by
  induction L with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    rw [List.flatMap_cons, List.pairwise_append]
    rw [List.pairwise_cons] at hcross
    refine ⟨heach a (List.mem_cons_self ..),
            ih (fun b hb => heach b (List.mem_cons_of_mem _ hb)) hcross.2, ?_⟩
    intro x hx y hy
    rw [List.mem_flatMap] at hy
    rcases hy with ⟨b, hb, hyb⟩
    exact hcross.1 b hb x hx y hyb

/-! ### 3. Tuple Concatenation & Strong Product Lemmas -/

def concat2 {n d1 d2 : Nat} (u : Fin d1 → Fin n) (v : Fin d2 → Fin n) : Fin (d1 + d2) → Fin n :=
  fun i => if h : i.val < d1 then u ⟨i.val, h⟩ else v ⟨i.val - d1, by omega⟩

theorem powConf_concat2_left {n d1 d2 : Nat} {u1 u2 : Fin d1 → Fin n} {v1 v2 : Fin d2 → Fin n}
    (h : powConf n (d1 + d2) (concat2 u1 v1) (concat2 u2 v2)) : powConf n d1 u1 u2 := by
  intro i
  have hi := h ⟨i.val, by omega⟩
  simpa [concat2, i.isLt] using hi

theorem powConf_concat2_right {n d1 d2 : Nat} {u1 u2 : Fin d1 → Fin n} {v1 v2 : Fin d2 → Fin n}
    (h : powConf n (d1 + d2) (concat2 u1 v1) (concat2 u2 v2)) : powConf n d2 v1 v2 := by
  intro j
  have hj := h ⟨d1 + j.val, by omega⟩
  have hnot : ¬ (d1 + j.val < d1) := by omega
  have hsub : d1 + j.val - d1 = j.val := by omega
  simpa [concat2, hnot, hsub] using hj

def prod2 {α β γ : Type} (L1 : List α) (L2 : List β) (f : α → β → γ) : List γ :=
  L1.flatMap (fun x => L2.map (f x))

theorem prod2_length {α β γ : Type} (L1 : List α) (L2 : List β) (f : α → β → γ) :
    (prod2 L1 L2 f).length = L1.length * L2.length := by
  induction L1 with
  | nil => simp [prod2]
  | cons a t ih =>
    simp [prod2, List.flatMap_cons, List.length_append, List.length_map, Nat.succ_mul] at ih ⊢
    omega

theorem mem_prod2 {α β γ : Type} {L1 : List α} {L2 : List β} {f : α → β → γ} {z : γ} :
    z ∈ prod2 L1 L2 f ↔ ∃ x ∈ L1, ∃ y ∈ L2, f x y = z := by
  simp [prod2, List.mem_flatMap, List.mem_map]

theorem pairwiseApart_prod2_concat {n d1 d2 : Nat}
    {L1 : List (Fin d1 → Fin n)} {L2 : List (Fin d2 → Fin n)}
    (h1 : PairwiseApart (powConf n d1) L1) (h2 : PairwiseApart (powConf n d2) L2) :
    PairwiseApart (powConf n (d1 + d2)) (prod2 L1 L2 concat2) := by
  induction L1 with
  | nil => exact List.Pairwise.nil
  | cons a t ih =>
    rw [PairwiseApart, List.pairwise_cons] at h1
    rcases h1 with ⟨ha, ht⟩
    change PairwiseApart (powConf n (d1 + d2)) (L2.map (concat2 a) ++ prod2 t L2 concat2)
    apply pairwiseApart_append
    · rw [PairwiseApart, List.pairwise_map]
      exact List.Pairwise.imp (fun hnr hc => hnr (powConf_concat2_right hc)) h2
    · exact ih ht
    · intro x hx y hy hc
      rw [List.mem_map] at hx
      rcases hx with ⟨v1, _, rfl⟩
      rw [mem_prod2] at hy
      rcases hy with ⟨u2, hu2, v2, _, rfl⟩
      exact ha u2 hu2 (powConf_concat2_left hc)

theorem crossApart_prod2_left {n d1 d2 : Nat}
    {L1 L1' : List (Fin d1 → Fin n)} {L2 L2' : List (Fin d2 → Fin n)}
    (h : CrossApart (powConf n d1) L1 L1') :
    CrossApart (powConf n (d1 + d2)) (prod2 L1 L2 concat2) (prod2 L1' L2' concat2) := by
  intro x hx y hy hc
  rw [mem_prod2] at hx hy
  rcases hx with ⟨u1, hu1, v1, _, rfl⟩
  rcases hy with ⟨u2, hu2, v2, _, rfl⟩
  exact h u1 hu1 u2 hu2 (powConf_concat2_left hc)

theorem crossApart_prod2_right {n d1 d2 : Nat}
    {L1 L1' : List (Fin d1 → Fin n)} {L2 L2' : List (Fin d2 → Fin n)}
    (h : CrossApart (powConf n d2) L2 L2') :
    CrossApart (powConf n (d1 + d2)) (prod2 L1 L2 concat2) (prod2 L1' L2' concat2) := by
  intro x hx y hy hc
  rw [mem_prod2] at hx hy
  rcases hx with ⟨u1, _, v1, hv1, rfl⟩
  rcases hy with ⟨u2, _, v2, hv2, rfl⟩
  exact h v1 hv1 v2 hv2 (powConf_concat2_right hc)

/-! ### 4. Fast Pure-Kernel 58-Loop Combinators & 58-Type Alphabet -/

abbrev Ty := Fin 58

def checkAllLoop (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | k + 1 => p k && checkAllLoop p k

theorem checkAllLoop_sound {p : Nat → Bool} {m : Nat} (h : checkAllLoop p m = true) :
    ∀ k, k < m → p k = true := by
  induction m with
  | zero => intro k hk; omega
  | succ m ih =>
    simp only [checkAllLoop, Bool.and_eq_true] at h
    intro k hk
    by_cases hkm : k = m
    · subst hkm; exact h.1
    · exact ih h.2 k (by omega)

theorem checkAll58_sound {p : Nat → Bool} (h : checkAllLoop p 58 = true) :
    ∀ a : Ty, p a.val = true :=
  fun a => checkAllLoop_sound h a.val a.isLt

theorem checkAll58x58_sound {p : Nat → Nat → Bool}
    (h : checkAllLoop (fun a => checkAllLoop (fun b => p a b) 58) 58 = true) :
    ∀ a b : Ty, p a.val b.val = true :=
  fun a b => checkAllLoop_sound (checkAllLoop_sound h a.val a.isLt) b.val b.isLt

def fam58 (t : Nat) : Nat :=
  match t with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 0
  | 5 => 0
  | 6 => 0
  | 7 => 0
  | 8 => 1
  | 9 => 1
  | 10 => 2
  | 11 => 2
  | 12 => 2
  | 13 => 2
  | 14 => 2
  | 15 => 2
  | 16 => 2
  | 17 => 2
  | 18 => 3
  | 19 => 3
  | 20 => 3
  | 21 => 3
  | 22 => 3
  | 23 => 3
  | 24 => 3
  | 25 => 3
  | 26 => 4
  | 27 => 4
  | 28 => 4
  | 29 => 4
  | 30 => 4
  | 31 => 4
  | 32 => 4
  | 33 => 4
  | 34 => 4
  | 35 => 4
  | 36 => 4
  | 37 => 4
  | 38 => 4
  | 39 => 4
  | 40 => 4
  | 41 => 4
  | 42 => 5
  | 43 => 5
  | 44 => 5
  | 45 => 5
  | 46 => 5
  | 47 => 5
  | 48 => 5
  | 49 => 5
  | 50 => 6
  | 51 => 6
  | 52 => 6
  | 53 => 6
  | 54 => 6
  | 55 => 6
  | 56 => 6
  | 57 => 6
  | _ => 0

def mask58 (t : Nat) : Nat :=
  match t with
  | 0 => 1
  | 1 => 3
  | 2 => 5
  | 3 => 7
  | 4 => 9
  | 5 => 11
  | 6 => 13
  | 7 => 15
  | 8 => 2
  | 9 => 3
  | 10 => 4
  | 11 => 5
  | 12 => 20
  | 13 => 21
  | 14 => 68
  | 15 => 69
  | 16 => 84
  | 17 => 85
  | 18 => 8
  | 19 => 9
  | 20 => 24
  | 21 => 25
  | 22 => 40
  | 23 => 41
  | 24 => 56
  | 25 => 57
  | 26 => 16
  | 27 => 20
  | 28 => 24
  | 29 => 28
  | 30 => 48
  | 31 => 52
  | 32 => 56
  | 33 => 60
  | 34 => 80
  | 35 => 84
  | 36 => 88
  | 37 => 92
  | 38 => 112
  | 39 => 116
  | 40 => 120
  | 41 => 124
  | 42 => 32
  | 43 => 40
  | 44 => 48
  | 45 => 56
  | 46 => 96
  | 47 => 104
  | 48 => 112
  | 49 => 120
  | 50 => 64
  | 51 => 68
  | 52 => 80
  | 53 => 84
  | 54 => 96
  | 55 => 100
  | 56 => 112
  | 57 => 116
  | _ => 1

def sigTyVal (t : Nat) : Nat :=
  match t with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 2
  | 5 => 3
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | 10 => 18
  | 11 => 19
  | 12 => 20
  | 13 => 21
  | 14 => 22
  | 15 => 23
  | 16 => 24
  | 17 => 25
  | 18 => 10
  | 19 => 11
  | 20 => 12
  | 21 => 13
  | 22 => 14
  | 23 => 15
  | 24 => 16
  | 25 => 17
  | 26 => 26
  | 27 => 28
  | 28 => 27
  | 29 => 29
  | 30 => 34
  | 31 => 36
  | 32 => 35
  | 33 => 37
  | 34 => 30
  | 35 => 32
  | 36 => 31
  | 37 => 33
  | 38 => 38
  | 39 => 40
  | 40 => 39
  | 41 => 41
  | 42 => 50
  | 43 => 51
  | 44 => 52
  | 45 => 53
  | 46 => 54
  | 47 => 55
  | 48 => 56
  | 49 => 57
  | 50 => 42
  | 51 => 43
  | 52 => 44
  | 53 => 45
  | 54 => 46
  | 55 => 47
  | 56 => 48
  | 57 => 49
  | _ => 0

def pow2_58 (t : Nat) : Nat :=
  match t with
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | 3 => 8
  | 4 => 16
  | 5 => 32
  | 6 => 64
  | 7 => 128
  | 8 => 256
  | 9 => 512
  | 10 => 1024
  | 11 => 2048
  | 12 => 4096
  | 13 => 8192
  | 14 => 16384
  | 15 => 32768
  | 16 => 65536
  | 17 => 131072
  | 18 => 262144
  | 19 => 524288
  | 20 => 1048576
  | 21 => 2097152
  | 22 => 4194304
  | 23 => 8388608
  | 24 => 16777216
  | 25 => 33554432
  | 26 => 67108864
  | 27 => 134217728
  | 28 => 268435456
  | 29 => 536870912
  | 30 => 1073741824
  | 31 => 2147483648
  | 32 => 4294967296
  | 33 => 8589934592
  | 34 => 17179869184
  | 35 => 34359738368
  | 36 => 68719476736
  | 37 => 137438953472
  | 38 => 274877906944
  | 39 => 549755813888
  | 40 => 1099511627776
  | 41 => 2199023255552
  | 42 => 4398046511104
  | 43 => 8796093022208
  | 44 => 17592186044416
  | 45 => 35184372088832
  | 46 => 70368744177664
  | 47 => 140737488355328
  | 48 => 281474976710656
  | 49 => 562949953421312
  | 50 => 1125899906842624
  | 51 => 2251799813685248
  | 52 => 4503599627370496
  | 53 => 9007199254740992
  | 54 => 18014398509481984
  | 55 => 36028797018963968
  | 56 => 72057594037927936
  | 57 => 144115188075855872
  | _ => 0

def tconf58 (t : Nat) : Nat :=
  match t with
  | 0 => 1
  | 1 => 514
  | 2 => 174084
  | 3 => 174600
  | 4 => 44564496
  | 5 => 44565024
  | 6 => 44738624
  | 7 => 44739200
  | 8 => 256
  | 9 => 682
  | 10 => 1024
  | 11 => 2252
  | 12 => 2931986272256
  | 13 => 2931986276556
  | 14 => 191402984163262464
  | 15 => 191402984163279052
  | 16 => 191405916149579776
  | 17 => 191405916149645516
  | 18 => 262144
  | 19 => 524528
  | 20 => 3518384570368
  | 21 => 3518385619184
  | 22 => 747667911081984
  | 23 => 747667915276528
  | 24 => 751186307186688
  | 25 => 751186323964144
  | 26 => 67108864
  | 27 => 134426624
  | 28 => 321912832
  | 29 => 590557184
  | 30 => 897202562007040
  | 31 => 897203635957760
  | 32 => 897205836709888
  | 33 => 897210131886080
  | 34 => 229683598175764480
  | 35 => 229683615355842560
  | 36 => 229683649768849408
  | 37 => 229683718488535040
  | 38 => 230581057362067456
  | 39 => 230581332240183296
  | 40 => 230581882049265664
  | 41 => 230582981561102336
  | 42 => 4398046511104
  | 43 => 8796155936768
  | 44 => 21731460775936
  | 45 => 39323709734912
  | 46 => 270286346386407424
  | 47 => 270356715193499648
  | 48 => 270501591893671936
  | 49 => 270783066933297152
  | 50 => 1125899906842624
  | 51 => 2251799813931008
  | 52 => 4507980494012416
  | 53 => 9011580121628672
  | 54 => 19069929672146944
  | 55 => 37084328181874688
  | 56 => 73117506067234816
  | 57 => 145175100105408512
  | _ => 0

def tmustsep58 (t : Nat) : Nat :=
  match t with
  | 0 => 288230376151711743
  | 1 => 288230376151711231
  | 2 => 288230376151537663
  | 3 => 288230376151537151
  | 4 => 288230376107147263
  | 5 => 288230376107146751
  | 6 => 288230376106973183
  | 7 => 288230376106972671
  | 8 => 288230376151711743
  | 9 => 288230376151711573
  | 10 => 288230376151711743
  | 11 => 288230376151711539
  | 12 => 288227444165443583
  | 13 => 288227444165443379
  | 14 => 96827391988465663
  | 15 => 96827391988465459
  | 16 => 96824460002197503
  | 17 => 96824460002197299
  | 18 => 288230376151711743
  | 19 => 288230376151711503
  | 20 => 288226857768189951
  | 21 => 288226857768189711
  | 22 => 287482708244824063
  | 23 => 287482708244823823
  | 24 => 287479189861302271
  | 25 => 287479189861302031
  | 26 => 288230376151711743
  | 27 => 288230376151502847
  | 28 => 288230376098234367
  | 29 => 288230376098025471
  | 30 => 287333174663446527
  | 31 => 287333174663237631
  | 32 => 287333174609969151
  | 33 => 287333174609760255
  | 34 => 58546795155816447
  | 35 => 58546795155607551
  | 36 => 58546795102339071
  | 37 => 58546795102130175
  | 38 => 57649593667551231
  | 39 => 57649593667342335
  | 40 => 57649593614073855
  | 41 => 57649593613864959
  | 42 => 288230376151711743
  | 43 => 288230376088797183
  | 44 => 288226236876980223
  | 45 => 288226236814065663
  | 46 => 18014398509481983
  | 47 => 18014398446567423
  | 48 => 18010259234750463
  | 49 => 18010259171835903
  | 50 => 288230376151711743
  | 51 => 288230376151465983
  | 52 => 288225995285069823
  | 53 => 288225995284824063
  | 54 => 287174844989046783
  | 55 => 287174844988801023
  | 56 => 287170464122404863
  | 57 => 287170464122159103
  | _ => 0

def typedSepNat (a b : Nat) : Bool :=
  let fa := fam58 a
  let fb := fam58 b
  let ma := mask58 a
  let mb := mask58 b
  ((fa == fb) && (ma != mb)) ||
    ((ma &&& pow2_58 fb) == 0) ||
    ((mb &&& pow2_58 fa) == 0)

def typedSep (a b : Ty) : Bool := typedSepNat a.val b.val

theorem sigTyVal_lt : ∀ a : Ty, sigTyVal a.val < 58 := by
  intro a
  have h := checkAll58_sound (p := fun k => decide (sigTyVal k < 58)) rfl a
  exact of_decide_eq_true h

def sigTy (a : Ty) : Ty := ⟨sigTyVal a.val, sigTyVal_lt a⟩

theorem typedSep_symm : ∀ a b : Ty, typedSep a b = typedSep b a := by
  intro a b
  have h := checkAll58x58_sound (p := fun x y => typedSepNat x y == typedSepNat y x) rfl a b
  exact beq_iff_eq.mp h

theorem typedSep_irrefl : ∀ a : Ty, typedSep a a = false := by
  intro a
  have h := checkAll58_sound (p := fun x => !(typedSepNat x x)) rfl a
  simpa [typedSep] using h

theorem typedSep_sig : ∀ a b : Ty, typedSep (sigTy a) (sigTy b) = typedSep a b := by
  intro a b
  have h := checkAll58x58_sound (p := fun x y => typedSepNat (sigTyVal x) (sigTyVal y) == typedSepNat x y) rfl a b
  exact beq_iff_eq.mp h

theorem pow2_58_eq : ∀ t : Ty, pow2_58 t.val = 2 ^ t.val := by
  intro t
  have h := checkAll58_sound (p := fun k => pow2_58 k == 2 ^ k) rfl t
  exact beq_iff_eq.mp h

theorem tconf58_and_pow2 : ∀ a b : Ty,
    ((tconf58 a.val &&& pow2_58 b.val) == 0) = typedSep a b := by
  intro a b
  have h := checkAll58x58_sound (p := fun x y => ((tconf58 x &&& pow2_58 y) == 0) == typedSepNat x y) rfl a b
  exact beq_iff_eq.mp h

theorem tmustsep58_and_pow2 : ∀ a b : Ty,
    ((tmustsep58 a.val &&& pow2_58 b.val) == 0) = !((a.val == b.val) || typedSep a b) := by
  intro a b
  have h := checkAll58x58_sound
    (p := fun x y => ((tmustsep58 x &&& pow2_58 y) == 0) == !((x == y) || typedSepNat x y)) rfl a b
  exact beq_iff_eq.mp h

theorem and_pow2_eq_zero_iff (m : Nat) (b : Ty) :
    ((m &&& pow2_58 b.val) == 0) = true ↔ m.testBit b.val = false := by
  rw [pow2_58_eq b, beq_iff_eq]
  constructor
  · intro h
    have ht := congrArg (fun x => x.testBit b.val) h
    simp [Nat.testBit_and] at ht
    exact ht
  · intro h
    apply Nat.eq_of_testBit_eq
    intro k
    simp only [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hk : b.val = k
    · subst hk; simp [h]
    · simp [hk]

theorem and_eq_zero_imp_false {m1 m2 : Nat} (h : ((m1 &&& m2) == 0) = true)
    {k : Nat} (hk1 : m1.testBit k = true) : m2.testBit k = false := by
  rw [beq_iff_eq] at h
  have ht := congrArg (fun x => x.testBit k) h
  simp [Nat.testBit_and, hk1] at ht
  exact ht

theorem tconf58_testBit (a b : Ty) : (tconf58 a.val).testBit b.val = !(typedSep a b) := by
  cases h : typedSep a b
  · cases ht : (tconf58 a.val).testBit b.val
    · exfalso
      have h0 := (and_pow2_eq_zero_iff (tconf58 a.val) b).mpr ht
      rw [tconf58_and_pow2, h] at h0
      exact Bool.noConfusion h0
    · rfl
  · have h0 : ((tconf58 a.val &&& pow2_58 b.val) == 0) = true := by rw [tconf58_and_pow2]; exact h
    exact (and_pow2_eq_zero_iff (tconf58 a.val) b).mp h0

theorem tmustsep58_testBit (a b : Ty) :
    (tmustsep58 a.val).testBit b.val = ((a.val == b.val) || typedSep a b) := by
  cases h : ((a.val == b.val) || typedSep a b)
  · have h0 : ((tmustsep58 a.val &&& pow2_58 b.val) == 0) = true := by
      rw [tmustsep58_and_pow2, h]; rfl
    exact (and_pow2_eq_zero_iff (tmustsep58 a.val) b).mp h0
  · cases ht : (tmustsep58 a.val).testBit b.val
    · exfalso
      have h0 := (and_pow2_eq_zero_iff (tmustsep58 a.val) b).mpr ht
      rw [tmustsep58_and_pow2, h] at h0
      exact Bool.noConfusion h0
    · rfl

theorem tsepFast_sound {a b : Ty}
    (h : ((tconf58 a.val &&& pow2_58 b.val) == 0) = true) : typedSep a b = true := by
  rw [tconf58_and_pow2] at h
  exact h

/-! ### 5. 58-Type Realisation on C_n^⊠d -/

structure Realisation (n d : Nat) where
  cell : Ty → List (Fin d → Fin n)
  hindep : ∀ a : Ty, PairwiseApart (powConf n d) (cell a)
  hsep : ∀ a b : Ty, typedSep a b = true → CrossApart (powConf n d) (cell a) (cell b)

def HasRealisation (n d : Nat) (w : Ty → Nat) : Prop :=
  ∃ R : Realisation n d, ∀ a : Ty, (R.cell a).length = w a

def sigmaRealisation {n d : Nat} (R : Realisation n d) : Realisation n d where
  cell a := R.cell (sigTy a)
  hindep a := R.hindep (sigTy a)
  hsep a b hab := R.hsep (sigTy a) (sigTy b) (by rw [typedSep_sig]; exact hab)

theorem hasRealisation_sigma {n d : Nat} {w : Ty → Nat} (h : HasRealisation n d w) :
    HasRealisation n d (fun a => w (sigTy a)) := by
  rcases h with ⟨R, hR⟩
  exact ⟨sigmaRealisation R, fun a => hR (sigTy a)⟩

theorem hasRealisation_congr {n d : Nat} {w1 w2 : Ty → Nat}
    (h : HasRealisation n d w1) (heq : ∀ a : Ty, w1 a = w2 a) : HasRealisation n d w2 := by
  rcases h with ⟨R, hR⟩
  exact ⟨R, fun a => (hR a).trans (heq a)⟩

/-! ### 6. Fast Bitmask-Compressed Leaf Lists (Shared by Rules & Terminals) -/

def buildLeafMask (cf : Nat → Nat) : List Nat → Nat → Nat → Option (Nat × Nat)
  | [], dm, dmc => some (dm, dmc)
  | d :: ds, dm, dmc =>
    if d < 58 then
      let p := pow2_58 d
      if ((dmc &&& p) == 0) then
        buildLeafMask cf ds (dm ||| p) (dmc ||| cf d)
      else none
    else none

theorem buildLeafMask_spec (cf : Nat → Nat) :
    ∀ (ds : List Nat) (dm0 dmc0 dm dmc : Nat),
      buildLeafMask cf ds dm0 dmc0 = some (dm, dmc) →
      (∀ d ∈ ds, ∃ _ : d < 58, dmc0.testBit d = false) ∧
      (ds.Pairwise (fun d1 d2 => ∃ (_ : d1 < 58) (_ : d2 < 58), (cf d1).testBit d2 = false)) ∧
      (∀ k, dm.testBit k = (dm0.testBit k || ds.any (fun d => decide (d = k)))) ∧
      (∀ k, dmc.testBit k = (dmc0.testBit k || ds.any (fun d => (cf d).testBit k))) := by
  intro ds
  induction ds with
  | nil =>
    intro dm0 dmc0 dm dmc h
    simp [buildLeafMask] at h
    rcases h with ⟨rfl, rfl⟩
    refine ⟨?_, List.Pairwise.nil, ?_, ?_⟩
    · intro d hd; cases hd
    · intro k; simp
    · intro k; simp
  | cons d tl ih =>
    intro dm0 dmc0 dm dmc h
    simp only [buildLeafMask] at h
    split at h
    · rename_i hd
      split at h
      · rename_i hok
        have hbit0 : dmc0.testBit d = false :=
          (and_pow2_eq_zero_iff dmc0 ⟨d, hd⟩).mp hok
        have ⟨hmem, hpw, hdm, hdmc⟩ := ih _ _ _ _ h
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro x hx
          rw [List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨hd, hbit0⟩
          · obtain ⟨hxlt, hxbit⟩ := hmem x hx
            rw [Nat.testBit_or, Bool.or_eq_false_iff] at hxbit
            exact ⟨hxlt, hxbit.1⟩
        · rw [List.pairwise_cons]
          refine ⟨?_, hpw⟩
          intro x hx
          obtain ⟨hxlt, hxbit⟩ := hmem x hx
          rw [Nat.testBit_or, Bool.or_eq_false_iff] at hxbit
          exact ⟨hd, hxlt, hxbit.2⟩
        · intro k
          rw [hdm k, Nat.testBit_or, pow2_58_eq ⟨d, hd⟩, Nat.testBit_two_pow]
          simp [List.any_cons, Bool.or_assoc]
        · intro k
          rw [hdmc k, Nat.testBit_or]
          simp [List.any_cons, Bool.or_assoc]
      · cases h
    · cases h

structure LeafEntry where
  c : Nat
  ds : List Nat
  dm : Nat
  dmc : Nat

def compileLeaves (cf : Nat → Nat) : List (Nat × List Nat) → Option (List LeafEntry)
  | [] => some []
  | (c, ds) :: rest =>
    if c < 58 then
      match buildLeafMask cf ds 0 0, compileLeaves cf rest with
      | some (dm, dmc), some cre => some (⟨c, ds, dm, dmc⟩ :: cre)
      | _, _ => none
    else none

def checkLeafPair (e1 e2 : LeafEntry) : Bool :=
  ((tconf58 e1.c &&& pow2_58 e2.c) == 0) || ((e1.dm &&& e2.dmc) == 0)

def checkLeafCross (l1 l2 : List LeafEntry) : Bool :=
  l1.all (fun e1 => l2.all (fun e2 => checkLeafPair e1 e2))

def checkLeafInside : List LeafEntry → Bool
  | [] => true
  | e :: es => es.all (fun e2 => checkLeafPair e e2) && checkLeafInside es

def LeafSound (cf : Nat → Nat) (e : LeafEntry) : Prop :=
  e.c < 58 ∧
  (∀ d ∈ e.ds, d < 58) ∧
  (e.ds.Pairwise (fun d1 d2 => ∃ (_ : d1 < 58) (_ : d2 < 58), (cf d1).testBit d2 = false)) ∧
  (∀ k, e.dm.testBit k = e.ds.any (fun d => decide (d = k))) ∧
  (∀ k, e.dmc.testBit k = e.ds.any (fun d => (cf d).testBit k))

theorem compileLeaves_spec (cf : Nat → Nat) :
    ∀ (raw : List (Nat × List Nat)) (ls : List LeafEntry),
      compileLeaves cf raw = some ls →
      (raw = ls.map (fun e => (e.c, e.ds))) ∧ (∀ e ∈ ls, LeafSound cf e) := by
  intro raw
  induction raw with
  | nil =>
    intro ls h
    simp [compileLeaves] at h
    subst h
    exact ⟨rfl, fun e he => by cases he⟩
  | cons p tl ih =>
    rcases p with ⟨c, ds⟩
    intro ls h
    simp only [compileLeaves] at h
    split at h
    · rename_i hc
      cases hbm : buildLeafMask cf ds 0 0 with
      | none => simp [hbm] at h
      | some dm_pair =>
        rcases dm_pair with ⟨dm, dmc⟩
        cases hrest : compileLeaves cf tl with
        | none => simp [hbm, hrest] at h
        | some cre =>
          simp [hbm, hrest] at h
          subst h
          have ⟨hraw, hls⟩ := ih cre hrest
          have ⟨hmem, hpw, hdm, hdmc⟩ := buildLeafMask_spec cf ds 0 0 dm dmc hbm
          refine ⟨by simp [hraw], ?_⟩
          intro e he
          rw [List.mem_cons] at he
          rcases he with rfl | he
          · refine ⟨hc, fun d hd => (hmem d hd).1, hpw, ?_, ?_⟩
            · intro k; simpa [Nat.testBit_zero] using hdm k
            · intro k; simpa [Nat.testBit_zero] using hdmc k
          · exact hls e he
    · cases h

theorem leafPair_tconf_sep {e1 e2 : LeafEntry}
    (hs1 : LeafSound tconf58 e1) (hs2 : LeafSound tconf58 e2)
    (hp : checkLeafPair e1 e2 = true) :
    typedSep ⟨e1.c, hs1.1⟩ ⟨e2.c, hs2.1⟩ = true ∨
    (∀ d1 ∈ e1.ds, ∀ d2 ∈ e2.ds, ∀ (h1 : d1 < 58) (h2 : d2 < 58), typedSep ⟨d1, h1⟩ ⟨d2, h2⟩ = true) := by
  simp only [checkLeafPair, Bool.or_eq_true] at hp
  rcases hp with hc | hd
  · exact Or.inl (tsepFast_sound hc)
  · right
    intro d1 hd1 d2 hd2 h1 h2
    have hm1 : e1.dm.testBit d1 = true := by
      rw [hs1.2.2.2.1 d1, List.any_eq_true]
      exact ⟨d1, hd1, by simp⟩
    have hm2 : e2.dmc.testBit d1 = false := and_eq_zero_imp_false hd hm1
    rw [hs2.2.2.2.2 d1, Bool.eq_false_iff] at hm2
    have hbit : (tconf58 d2).testBit d1 = false := by
      cases hb : (tconf58 d2).testBit d1
      · rfl
      · exfalso; apply hm2; rw [List.any_eq_true]; exact ⟨d2, hd2, hb⟩
    rw [tconf58_testBit ⟨d2, h2⟩ ⟨d1, h1⟩, Bool.not_eq_false'] at hbit
    rw [typedSep_symm]; exact hbit

theorem leafPair_tmustsep_sep {e1 e2 : LeafEntry}
    (hs1 : LeafSound tmustsep58 e1) (hs2 : LeafSound tmustsep58 e2)
    (hp : checkLeafPair e1 e2 = true) :
    typedSep ⟨e1.c, hs1.1⟩ ⟨e2.c, hs2.1⟩ = true ∨
    (∀ d1 ∈ e1.ds, ∀ d2 ∈ e2.ds, ∀ (h1 : d1 < 58) (h2 : d2 < 58),
      d1 ≠ d2 ∧ typedSep ⟨d1, h1⟩ ⟨d2, h2⟩ = false) := by
  simp only [checkLeafPair, Bool.or_eq_true] at hp
  rcases hp with hc | hd
  · exact Or.inl (tsepFast_sound hc)
  · right
    intro d1 hd1 d2 hd2 h1 h2
    have hm1 : e1.dm.testBit d1 = true := by
      rw [hs1.2.2.2.1 d1, List.any_eq_true]
      exact ⟨d1, hd1, by simp⟩
    have hm2 : e2.dmc.testBit d1 = false := and_eq_zero_imp_false hd hm1
    rw [hs2.2.2.2.2 d1, Bool.eq_false_iff] at hm2
    have hbit : (tmustsep58 d2).testBit d1 = false := by
      cases hb : (tmustsep58 d2).testBit d1
      · rfl
      · exfalso; apply hm2; rw [List.any_eq_true]; exact ⟨d2, hd2, hb⟩
    rw [tmustsep58_testBit ⟨d2, h2⟩ ⟨d1, h1⟩, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbit
    exact ⟨Ne.symm hbit.1, by rw [typedSep_symm]; exact hbit.2⟩

/-! ### 7. 4-Tuple Terminal Bucket Verification & Soundness -/

abbrev Term4Bucket := List (Nat × Nat × List (Nat × List Nat))

structure CompiledAB where
  a : Nat
  b : Nat
  leaves : List LeafEntry

def compileAB (cf : Nat → Nat) : Term4Bucket → Option (List CompiledAB)
  | [] => some []
  | (a, b, cs) :: rest =>
    if a < 58 && b < 58 then
      match compileLeaves cf cs, compileAB cf rest with
      | some ls, some cr =>
        if checkLeafInside ls then some (⟨a, b, ls⟩ :: cr) else none
      | _, _ => none
    else none

def checkABPair (x y : CompiledAB) : Bool :=
  ((tconf58 x.a &&& pow2_58 y.a) == 0) ||
  ((tconf58 x.b &&& pow2_58 y.b) == 0) ||
  checkLeafCross x.leaves y.leaves

def checkABInside : List CompiledAB → Bool
  | [] => true
  | x :: xs => xs.all (fun y => checkABPair x y) && checkABInside xs

def checkTerm4Bucket (T : Term4Bucket) : Bool :=
  match compileAB tconf58 T with
  | some cs => checkABInside cs
  | none => false

def evalDList (w : Ty → Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (if h : d < 58 then w ⟨d, h⟩ else 0) + evalDList w ds

def evalCList (w2 w3 : Ty → Nat) : List (Nat × List Nat) → Nat
  | [] => 0
  | (c, ds) :: rest =>
    (if h : c < 58 then w2 ⟨c, h⟩ else 0) * evalDList w3 ds + evalCList w2 w3 rest

def evalTerm4Bucket (T : Term4Bucket) (w0 w1 w2 w3 : Ty → Nat) : Nat :=
  match T with
  | [] => 0
  | (a, b, cs) :: rest =>
    (if ha : a < 58 then w0 ⟨a, ha⟩ else 0) *
    (if hb : b < 58 then w1 ⟨b, hb⟩ else 0) *
    evalCList w2 w3 cs + evalTerm4Bucket rest w0 w1 w2 w3

def wordsOfDList {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    (a b c : Nat) (ds : List Nat) : List (Fin (d0 + d1 + d2 + d3) → Fin n) :=
  let L0 := if ha : a < 58 then R0.cell ⟨a, ha⟩ else []
  let L1 := if hb : b < 58 then R1.cell ⟨b, hb⟩ else []
  let L2 := if hc : c < 58 then R2.cell ⟨c, hc⟩ else []
  let L01 := prod2 L0 L1 concat2
  let L012 := prod2 L01 L2 concat2
  (ds.map (fun d =>
    let L3 := if hd : d < 58 then R3.cell ⟨d, hd⟩ else []
    prod2 L012 L3 concat2)).flatten

def wordsOfCList {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    (a b : Nat) (cs : List (Nat × List Nat)) : List (Fin (d0 + d1 + d2 + d3) → Fin n) :=
  (cs.map (fun p => wordsOfDList R0 R1 R2 R3 a b p.1 p.2)).flatten

def wordsOfTerm4 {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    (T : Term4Bucket) : List (Fin (d0 + d1 + d2 + d3) → Fin n) :=
  (T.map (fun t => wordsOfCList R0 R1 R2 R3 t.1 t.2.1 t.2.2)).flatten

theorem mem_wordsOfDList {n d0 d1 d2 d3 : Nat}
    {R0 : Realisation n d0} {R1 : Realisation n d1}
    {R2 : Realisation n d2} {R3 : Realisation n d3}
    {a b c : Nat} {ds : List Nat} {w}
    (hw : w ∈ wordsOfDList R0 R1 R2 R3 a b c ds) :
    ∃ (ha : a < 58) (hb : b < 58) (hc : c < 58) (d : Nat) (_ : d ∈ ds) (hd : d < 58)
      (u0 : Fin d0 → Fin n) (_ : u0 ∈ R0.cell ⟨a, ha⟩)
      (u1 : Fin d1 → Fin n) (_ : u1 ∈ R1.cell ⟨b, hb⟩)
      (u2 : Fin d2 → Fin n) (_ : u2 ∈ R2.cell ⟨c, hc⟩)
      (u3 : Fin d3 → Fin n) (_ : u3 ∈ R3.cell ⟨d, hd⟩),
      w = concat2 (concat2 (concat2 u0 u1) u2) u3 := by
  simp only [wordsOfDList, List.mem_flatten, List.mem_map] at hw
  rcases hw with ⟨L, ⟨d, hdmem, rfl⟩, hwL⟩
  rw [mem_prod2] at hwL
  rcases hwL with ⟨u012, hu012, u3, hu3, rfl⟩
  rw [mem_prod2] at hu012
  rcases hu012 with ⟨u01, hu01, u2, hu2, rfl⟩
  rw [mem_prod2] at hu01
  rcases hu01 with ⟨u0, hu0, u1, hu1, rfl⟩
  by_cases ha : a < 58
  · by_cases hb : b < 58
    · by_cases hc : c < 58
      · by_cases hd : d < 58
        · simp only [ha, hb, hc, hd, dite_true] at hu0 hu1 hu2 hu3
          exact ⟨ha, hb, hc, d, hdmem, hd, u0, hu0, u1, hu1, u2, hu2, u3, hu3, rfl⟩
        · simp [hd] at hu3
      · simp [hc] at hu2
    · simp [hb] at hu1
  · simp [ha] at hu0

theorem length_wordsOfDList {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    (a b c : Nat) (ds : List Nat) :
    (wordsOfDList R0 R1 R2 R3 a b c ds).length =
      (if ha : a < 58 then (R0.cell ⟨a, ha⟩).length else 0) *
      (if hb : b < 58 then (R1.cell ⟨b, hb⟩).length else 0) *
      (if hc : c < 58 then (R2.cell ⟨c, hc⟩).length else 0) *
      evalDList (fun t => (R3.cell t).length) ds := by
  induction ds with
  | nil => simp [wordsOfDList, evalDList]
  | cons d tl ih =>
    simp only [wordsOfDList, List.map_cons, List.flatten_cons, List.length_append,
      prod2_length, evalDList, Nat.mul_add] at ih ⊢
    have hL0 : (if ha : a < 58 then R0.cell ⟨a, ha⟩ else []).length =
        if ha : a < 58 then (R0.cell ⟨a, ha⟩).length else 0 := by split <;> rfl
    have hL1 : (if hb : b < 58 then R1.cell ⟨b, hb⟩ else []).length =
        if hb : b < 58 then (R1.cell ⟨b, hb⟩).length else 0 := by split <;> rfl
    have hL2 : (if hc : c < 58 then R2.cell ⟨c, hc⟩ else []).length =
        if hc : c < 58 then (R2.cell ⟨c, hc⟩).length else 0 := by split <;> rfl
    have hL3 : (if hd : d < 58 then R3.cell ⟨d, hd⟩ else []).length =
        if hd : d < 58 then (R3.cell ⟨d, hd⟩).length else 0 := by split <;> rfl
    rw [hL0, hL1, hL2, hL3, ih]

theorem length_wordsOfCList {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    (a b : Nat) (cs : List (Nat × List Nat)) :
    (wordsOfCList R0 R1 R2 R3 a b cs).length =
      (if ha : a < 58 then (R0.cell ⟨a, ha⟩).length else 0) *
      (if hb : b < 58 then (R1.cell ⟨b, hb⟩).length else 0) *
      evalCList (fun t => (R2.cell t).length) (fun t => (R3.cell t).length) cs := by
  induction cs with
  | nil => simp [wordsOfCList, evalCList]
  | cons p tl ih =>
    rcases p with ⟨c, ds⟩
    simp only [wordsOfCList, List.map_cons, List.flatten_cons, List.length_append, evalCList] at ih ⊢
    rw [length_wordsOfDList, ih, Nat.mul_add, Nat.mul_assoc]

theorem length_wordsOfTerm4 {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    (T : Term4Bucket) :
    (wordsOfTerm4 R0 R1 R2 R3 T).length =
      evalTerm4Bucket T
        (fun t => (R0.cell t).length) (fun t => (R1.cell t).length)
        (fun t => (R2.cell t).length) (fun t => (R3.cell t).length) := by
  induction T with
  | nil => simp [wordsOfTerm4, evalTerm4Bucket]
  | cons t tl ih =>
    rcases t with ⟨a, b, cs⟩
    simp only [wordsOfTerm4, List.map_cons, List.flatten_cons, List.length_append, evalTerm4Bucket] at ih ⊢
    rw [length_wordsOfCList, ih]

theorem pairwiseApart_wordsOfDList {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    {a b : Nat} (ha : a < 58) (hb : b < 58)
    {e : LeafEntry} (hs : LeafSound tconf58 e) :
    PairwiseApart (powConf n (d0 + d1 + d2 + d3)) (wordsOfDList R0 R1 R2 R3 a b e.c e.ds) := by
  have hc : e.c < 58 := hs.1
  have h012 : PairwiseApart (powConf n (d0 + d1 + d2))
      (prod2 (prod2 (if h : a < 58 then R0.cell ⟨a, h⟩ else [])
                    (if h : b < 58 then R1.cell ⟨b, h⟩ else []) concat2)
             (if h : e.c < 58 then R2.cell ⟨e.c, h⟩ else []) concat2) := by
    simp only [ha, hb, hc, dite_true]
    exact pairwiseApart_prod2_concat
      (pairwiseApart_prod2_concat (R0.hindep ⟨a, ha⟩) (R1.hindep ⟨b, hb⟩))
      (R2.hindep ⟨e.c, hc⟩)
  apply pairwiseApart_flatten
  · intro L hL
    rw [List.mem_map] at hL
    rcases hL with ⟨d, _, rfl⟩
    by_cases hd : d < 58
    · simp only [hd, dite_true]
      exact pairwiseApart_prod2_concat h012 (R3.hindep ⟨d, hd⟩)
    · simp only [hd, dite_false]
      exact pairwiseApart_prod2_concat h012 List.Pairwise.nil
  · rw [List.pairwise_map]
    refine List.Pairwise.imp (fun hsep => ?_) hs.2.2.1
    rcases hsep with ⟨h1, h2, hbit⟩
    rw [tconf58_testBit ⟨_, h1⟩ ⟨_, h2⟩, Bool.not_eq_false'] at hbit
    simp only [h1, h2, dite_true]
    exact crossApart_prod2_right (R3.hsep _ _ hbit)

theorem crossApart_wordsOfDList_leaf {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    {a1 b1 a2 b2 : Nat} {e1 e2 : LeafEntry}
    (hs1 : LeafSound tconf58 e1) (hs2 : LeafSound tconf58 e2)
    (hp : checkLeafPair e1 e2 = true) :
    CrossApart (powConf n (d0 + d1 + d2 + d3))
      (wordsOfDList R0 R1 R2 R3 a1 b1 e1.c e1.ds)
      (wordsOfDList R0 R1 R2 R3 a2 b2 e2.c e2.ds) := by
  intro w1 hw1 w2 hw2 hconf
  obtain ⟨ha1, hb1, hc1, d1, hd1m, hd1, u0, hu0, u1, hu1, u2, hu2, u3, hu3, rfl⟩ := mem_wordsOfDList hw1
  obtain ⟨ha2, hb2, hc2, d2, hd2m, hd2, v0, hv0, v1, hv1, v2, hv2, v3, hv3, rfl⟩ := mem_wordsOfDList hw2
  have h3 := powConf_concat2_right hconf
  have h2 := powConf_concat2_right (powConf_concat2_left hconf)
  rcases leafPair_tconf_sep hs1 hs2 hp with hsep2 | hsep3
  · exact R2.hsep ⟨e1.c, hc1⟩ ⟨e2.c, hc2⟩ hsep2 u2 hu2 v2 hv2 h2
  · exact R3.hsep ⟨d1, hd1⟩ ⟨d2, hd2⟩ (hsep3 d1 hd1m d2 hd2m hd1 hd2) u3 hu3 v3 hv3 h3

theorem crossApart_wordsOfCList_ab {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    {x y : CompiledAB}
    (hx : x.a < 58 ∧ x.b < 58 ∧ ∀ e ∈ x.leaves, LeafSound tconf58 e)
    (hy : y.a < 58 ∧ y.b < 58 ∧ ∀ e ∈ y.leaves, LeafSound tconf58 e)
    (hp : checkABPair x y = true) :
    CrossApart (powConf n (d0 + d1 + d2 + d3))
      (wordsOfCList R0 R1 R2 R3 x.a x.b (x.leaves.map (fun e => (e.c, e.ds))))
      (wordsOfCList R0 R1 R2 R3 y.a y.b (y.leaves.map (fun e => (e.c, e.ds)))) := by
  simp only [checkABPair, Bool.or_eq_true] at hp
  rcases hp with (hsepa | hsepb) | hcross
  · intro w1 hw1 w2 hw2 hconf
    simp only [wordsOfCList, List.mem_flatten, List.mem_map] at hw1 hw2
    rcases hw1 with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, hw1⟩
    rcases hw2 with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, hw2⟩
    obtain ⟨ha1, _, _, _, _, _, u0, hu0, _, _, _, _, _, _, rfl⟩ := mem_wordsOfDList hw1
    obtain ⟨ha2, _, _, _, _, _, v0, hv0, _, _, _, _, _, _, rfl⟩ := mem_wordsOfDList hw2
    have h0 := powConf_concat2_left (powConf_concat2_left (powConf_concat2_left hconf))
    exact R0.hsep ⟨x.a, ha1⟩ ⟨y.a, ha2⟩ (tsepFast_sound (a := ⟨x.a, ha1⟩) (b := ⟨y.a, ha2⟩) hsepa) u0 hu0 v0 hv0 h0
  · intro w1 hw1 w2 hw2 hconf
    simp only [wordsOfCList, List.mem_flatten, List.mem_map] at hw1 hw2
    rcases hw1 with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, hw1⟩
    rcases hw2 with ⟨_, ⟨_, ⟨_, _, rfl⟩, rfl⟩, hw2⟩
    obtain ⟨_, hb1, _, _, _, _, _, _, u1, hu1, _, _, _, _, rfl⟩ := mem_wordsOfDList hw1
    obtain ⟨_, hb2, _, _, _, _, _, _, v1, hv1, _, _, _, _, rfl⟩ := mem_wordsOfDList hw2
    have h1 := powConf_concat2_right (powConf_concat2_left (powConf_concat2_left hconf))
    exact R1.hsep ⟨x.b, hb1⟩ ⟨y.b, hb2⟩ (tsepFast_sound (a := ⟨x.b, hb1⟩) (b := ⟨y.b, hb2⟩) hsepb) u1 hu1 v1 hv1 h1
  · apply crossApart_flatten_left
    intro L1 hL1
    simp only [List.mem_map] at hL1
    rcases hL1 with ⟨_, ⟨e1, he1, rfl⟩, rfl⟩
    apply crossApart_flatten_right
    intro L2 hL2
    simp only [List.mem_map] at hL2
    rcases hL2 with ⟨_, ⟨e2, he2, rfl⟩, rfl⟩
    have hp12 : checkLeafPair e1 e2 = true :=
      List.all_eq_true.mp (List.all_eq_true.mp hcross e1 he1) e2 he2
    exact crossApart_wordsOfDList_leaf R0 R1 R2 R3 (hx.2.2 e1 he1) (hy.2.2 e2 he2) hp12

theorem pairwiseApart_wordsOfCList {n d0 d1 d2 d3 : Nat}
    (R0 : Realisation n d0) (R1 : Realisation n d1)
    (R2 : Realisation n d2) (R3 : Realisation n d3)
    {x : CompiledAB}
    (hx : x.a < 58 ∧ x.b < 58 ∧ ∀ e ∈ x.leaves, LeafSound tconf58 e)
    (hin : checkLeafInside x.leaves = true) :
    PairwiseApart (powConf n (d0 + d1 + d2 + d3))
      (wordsOfCList R0 R1 R2 R3 x.a x.b (x.leaves.map (fun e => (e.c, e.ds)))) := by
  have ⟨ha, hb, hls⟩ := hx
  unfold wordsOfCList
  rw [List.map_map]
  apply pairwiseApart_flatten
  · intro L hL
    rw [List.mem_map] at hL
    rcases hL with ⟨e, he, rfl⟩
    exact pairwiseApart_wordsOfDList R0 R1 R2 R3 ha hb (hls e he)
  · rw [List.pairwise_map]
    clear ha hb
    generalize x.leaves = ls at hls hin ⊢
    induction ls with
    | nil => exact List.Pairwise.nil
    | cons e es ih =>
      simp only [checkLeafInside, Bool.and_eq_true] at hin
      rw [List.pairwise_cons]
      refine ⟨?_, ih (fun e' he' => hls e' (List.mem_cons_of_mem _ he')) hin.2⟩
      intro e2 he2
      have hp := List.all_eq_true.mp hin.1 e2 he2
      exact crossApart_wordsOfDList_leaf R0 R1 R2 R3
        (hls e (List.mem_cons_self ..)) (hls e2 (List.mem_cons_of_mem _ he2)) hp

theorem compileAB_spec (cf : Nat → Nat) :
    ∀ (T : Term4Bucket) (cs : List CompiledAB),
      compileAB cf T = some cs →
      (T = cs.map (fun x => (x.a, x.b, x.leaves.map (fun e => (e.c, e.ds))))) ∧
      (∀ x ∈ cs, x.a < 58 ∧ x.b < 58 ∧ checkLeafInside x.leaves = true ∧ ∀ e ∈ x.leaves, LeafSound cf e) := by
  intro T
  induction T with
  | nil =>
    intro cs h
    simp [compileAB] at h
    subst h
    exact ⟨rfl, fun x hx => by cases hx⟩
  | cons t tl ih =>
    rcases t with ⟨a, b, cl⟩
    intro cs h
    simp only [compileAB] at h
    split at h
    · rename_i hab
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hab
      cases hcl : compileLeaves cf cl with
      | none => simp [hcl] at h
      | some ls =>
        cases hrest : compileAB cf tl with
        | none => simp [hcl, hrest] at h
        | some cr =>
          simp only [hcl, hrest] at h
          split at h
          · rename_i hin
            injection h with hcs
            subst hcs
            have ⟨hraw_l, hls⟩ := compileLeaves_spec cf cl ls hcl
            have ⟨hraw_t, hcr⟩ := ih cr hrest
            refine ⟨by simp [hraw_l, hraw_t], ?_⟩
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨hab.1, hab.2, hin, hls⟩
            · exact hcr x hx
          · cases h
    · cases h

theorem applyTerm4Bucket {n d0 d1 d2 d3 : Nat}
    {w0 w1 w2 w3 : Ty → Nat}
    (h0 : HasRealisation n d0 w0) (h1 : HasRealisation n d1 w1)
    (h2 : HasRealisation n d2 w2) (h3 : HasRealisation n d3 w3)
    (T : Term4Bucket) (hT : checkTerm4Bucket T = true) :
    ∃ S : IndepSet n (d0 + d1 + d2 + d3), S.words.length = evalTerm4Bucket T w0 w1 w2 w3 := by
  rcases h0 with ⟨R0, hR0⟩; rcases h1 with ⟨R1, hR1⟩
  rcases h2 with ⟨R2, hR2⟩; rcases h3 with ⟨R3, hR3⟩
  unfold checkTerm4Bucket at hT
  cases hcomp : compileAB tconf58 T with
  | none => simp [hcomp] at hT
  | some cs =>
    simp only [hcomp] at hT
    have ⟨hraw, hcs⟩ := compileAB_spec tconf58 T cs hcomp
    have hpw : PairwiseApart (powConf n (d0 + d1 + d2 + d3)) (wordsOfTerm4 R0 R1 R2 R3 T) := by
      rw [hraw]
      unfold wordsOfTerm4
      rw [List.map_map]
      apply pairwiseApart_flatten
      · intro L hL
        rw [List.mem_map] at hL
        rcases hL with ⟨x, hx, rfl⟩
        have hx' := hcs x hx
        exact pairwiseApart_wordsOfCList R0 R1 R2 R3 ⟨hx'.1, hx'.2.1, hx'.2.2.2⟩ hx'.2.2.1
      · rw [List.pairwise_map]
        clear hraw hcomp T
        induction cs with
        | nil => exact List.Pairwise.nil
        | cons x xs ih =>
          simp only [checkABInside, Bool.and_eq_true] at hT
          rw [List.pairwise_cons]
          refine ⟨?_, ih hT.2 (fun y hy => hcs y (List.mem_cons_of_mem _ hy))⟩
          intro y hy
          have hx' := hcs x (List.mem_cons_self ..)
          have hy' := hcs y (List.mem_cons_of_mem _ hy)
          have hp := List.all_eq_true.mp hT.1 y hy
          exact crossApart_wordsOfCList_ab R0 R1 R2 R3
            ⟨hx'.1, hx'.2.1, hx'.2.2.2⟩ ⟨hy'.1, hy'.2.1, hy'.2.2.2⟩ hp
    refine ⟨IndepSet.ofPairwiseApart _ hpw, ?_⟩
    rw [IndepSet.ofPairwiseApart, length_wordsOfTerm4]
    have hf0 : (fun t => (R0.cell t).length) = w0 := funext hR0
    have hf1 : (fun t => (R1.cell t).length) = w1 := funext hR1
    have hf2 : (fun t => (R2.cell t).length) = w2 := funext hR2
    have hf3 : (fun t => (R3.cell t).length) = w3 := funext hR3
    rw [hf0, hf1, hf2, hf3]

/-! ### 8. Arity-2 & Arity-3 Bucketed Substitution Rules & Soundness -/

abbrev Rule2Bucket := List (Nat × List (Nat × List Nat))
abbrev Rule3Bucket := Term4Bucket

structure CompiledA where
  a : Nat
  leaves : List LeafEntry

def compileA (cf : Nat → Nat) : Rule2Bucket → Option (List CompiledA)
  | [] => some []
  | (a, cs) :: rest =>
    if a < 58 then
      match compileLeaves cf cs, compileA cf rest with
      | some ls, some cr =>
        if checkLeafInside ls then some (⟨a, ls⟩ :: cr) else none
      | _, _ => none
    else none

def checkAPair (x y : CompiledA) : Bool :=
  ((tconf58 x.a &&& pow2_58 y.a) == 0) || checkLeafCross x.leaves y.leaves

def checkAInside : List CompiledA → Bool
  | [] => true
  | x :: xs => xs.all (fun y => checkAPair x y) && checkAInside xs

def checkRule2Bucket (R : Rule2Bucket) : Bool :=
  match compileA tmustsep58 R with
  | some cs => checkAInside cs
  | none => false

def checkRule3Bucket (R : Rule3Bucket) : Bool :=
  match compileAB tmustsep58 R with
  | some cs => checkABInside cs
  | none => false

def countOut (target : Nat) : List Nat → Nat
  | [] => 0
  | d :: ds => (if d == target then 1 else 0) + countOut target ds

def evalRule2Bucket (R : Rule2Bucket) (w0 w1 : Ty → Nat) (out : Ty) : Nat :=
  match R with
  | [] => 0
  | (i0, cs) :: rest =>
    let v0 := if h0 : i0 < 58 then w0 ⟨i0, h0⟩ else 0
    let sub := cs.foldl (fun acc p =>
      let v1 := if h1 : p.1 < 58 then w1 ⟨p.1, h1⟩ else 0
      acc + v0 * v1 * countOut out.val p.2) 0
    sub + evalRule2Bucket rest w0 w1 out

def evalRule3Bucket (R : Rule3Bucket) (w0 w1 w2 : Ty → Nat) (out : Ty) : Nat :=
  match R with
  | [] => 0
  | (i0, i1, cs) :: rest =>
    let v01 := (if h0 : i0 < 58 then w0 ⟨i0, h0⟩ else 0) *
               (if h1 : i1 < 58 then w1 ⟨i1, h1⟩ else 0)
    let sub := cs.foldl (fun acc p =>
      let v2 := if h2 : p.1 < 58 then w2 ⟨p.1, h2⟩ else 0
      acc + v01 * v2 * countOut out.val p.2) 0
    sub + evalRule3Bucket rest w0 w1 w2 out

def flatRule2 (R : Rule2Bucket) : List (Nat × Nat × Nat) :=
  R.flatMap (fun (i0, cs) => cs.flatMap (fun (i1, outs) => outs.map (fun o => (i0, i1, o))))

def flatRule3 (R : Rule3Bucket) : List (Nat × Nat × Nat × Nat) :=
  R.flatMap (fun (i0, i1, cs) => cs.flatMap (fun (i2, outs) => outs.map (fun o => (i0, i1, i2, o))))

theorem foldl_add_shift {α : Type} (L : List α) (f : α → Nat) (init : Nat) :
    L.foldl (fun acc x => acc + f x) init = init + L.foldl (fun acc x => acc + f x) 0 := by
  induction L generalizing init with
  | nil => simp
  | cons a tl ih =>
    simp only [List.foldl_cons, Nat.zero_add]
    rw [ih (init + f a), ih (f a), Nat.add_assoc]

theorem length_flatMap_eq_foldl {α β : Type} (L : List α) (f : α → List β) :
    (L.flatMap f).length = L.foldl (fun acc x => acc + (f x).length) 0 := by
  induction L with
  | nil => rfl
  | cons a tl ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.foldl_cons, Nat.zero_add,
        foldl_add_shift tl (fun x => (f x).length) (f a).length]

theorem foldl_add_append {α : Type} (L1 L2 : List α) (f : α → Nat) :
    (L1 ++ L2).foldl (fun acc x => acc + f x) 0 =
      L1.foldl (fun acc x => acc + f x) 0 + L2.foldl (fun acc x => acc + f x) 0 := by
  rw [List.foldl_append, foldl_add_shift]

theorem evalRule2Bucket_eq_flat (R : Rule2Bucket) (w0 w1 : Ty → Nat) (out : Ty) :
    evalRule2Bucket R w0 w1 out =
      ((flatRule2 R).filter (fun r => r.2.2 == out.val)).foldl
        (fun acc r => acc + (if h0 : r.1 < 58 then w0 ⟨r.1, h0⟩ else 0) *
                            (if h1 : r.2.1 < 58 then w1 ⟨r.2.1, h1⟩ else 0)) 0 := by
  induction R with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨i0, cs⟩
    change (cs.foldl (fun acc q => acc + (if h0 : i0 < 58 then w0 ⟨i0, h0⟩ else 0) *
              (if h1 : q.1 < 58 then w1 ⟨q.1, h1⟩ else 0) * countOut out.val q.2) 0) +
           evalRule2Bucket tl w0 w1 out =
           (((cs.flatMap (fun q => q.2.map (fun o => (i0, q.1, o)))) ++ flatRule2 tl).filter
              (fun r => r.2.2 == out.val)).foldl _ 0
    rw [List.filter_append, foldl_add_append, ih]
    congr 1
    clear ih tl
    induction cs with
    | nil => rfl
    | cons q cstl ihc =>
      rcases q with ⟨i1, outs⟩
      simp only [List.foldl_cons, Nat.zero_add, List.flatMap_cons, List.filter_append]
      rw [foldl_add_shift cstl, ihc, foldl_add_append]
      congr 1
      clear ihc cstl
      induction outs with
      | nil => simp [countOut]
      | cons o otl iho =>
        simp only [countOut, List.map_cons, List.filter_cons]
        cases ho : (o == out.val)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, iho]
        · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add, Nat.mul_add, Nat.mul_one]
          rw [foldl_add_shift, iho]

theorem evalRule3Bucket_eq_flat (R : Rule3Bucket) (w0 w1 w2 : Ty → Nat) (out : Ty) :
    evalRule3Bucket R w0 w1 w2 out =
      ((flatRule3 R).filter (fun r => r.2.2.2 == out.val)).foldl
        (fun acc r => acc + (if h0 : r.1 < 58 then w0 ⟨r.1, h0⟩ else 0) *
                            (if h1 : r.2.1 < 58 then w1 ⟨r.2.1, h1⟩ else 0) *
                            (if h2 : r.2.2.1 < 58 then w2 ⟨r.2.2.1, h2⟩ else 0)) 0 := by
  induction R with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨i0, i1, cs⟩
    change (cs.foldl (fun acc q => acc + (if h0 : i0 < 58 then w0 ⟨i0, h0⟩ else 0) *
              (if h1 : i1 < 58 then w1 ⟨i1, h1⟩ else 0) *
              (if h2 : q.1 < 58 then w2 ⟨q.1, h2⟩ else 0) * countOut out.val q.2) 0) +
           evalRule3Bucket tl w0 w1 w2 out =
           (((cs.flatMap (fun q => q.2.map (fun o => (i0, i1, q.1, o)))) ++ flatRule3 tl).filter
              (fun r => r.2.2.2 == out.val)).foldl _ 0
    rw [List.filter_append, foldl_add_append, ih]
    congr 1
    clear ih tl
    induction cs with
    | nil => rfl
    | cons q cstl ihc =>
      rcases q with ⟨i2, outs⟩
      simp only [List.foldl_cons, Nat.zero_add, List.flatMap_cons, List.filter_append]
      rw [foldl_add_shift cstl, ihc, foldl_add_append]
      congr 1
      clear ihc cstl
      induction outs with
      | nil => simp [countOut]
      | cons o otl iho =>
        simp only [countOut, List.map_cons, List.filter_cons]
        cases ho : (o == out.val)
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, iho]
        · simp only [↓reduceIte, List.foldl_cons, Nat.zero_add, Nat.mul_add, Nat.mul_one]
          rw [foldl_add_shift, iho]

def Row2Admiss (r1 r2 : Nat × Nat × Nat) : Prop :=
  ∃ (h10 : r1.1 < 58) (h11 : r1.2.1 < 58) (h1o : r1.2.2 < 58)
    (h20 : r2.1 < 58) (h21 : r2.2.1 < 58) (h2o : r2.2.2 < 58),
    (r1.2.2 = r2.2.2 ∨ typedSep ⟨r1.2.2, h1o⟩ ⟨r2.2.2, h2o⟩ = true) →
      typedSep ⟨r1.1, h10⟩ ⟨r2.1, h20⟩ = true ∨ typedSep ⟨r1.2.1, h11⟩ ⟨r2.2.1, h21⟩ = true

def Row3Admiss (r1 r2 : Nat × Nat × Nat × Nat) : Prop :=
  ∃ (h10 : r1.1 < 58) (h11 : r1.2.1 < 58) (h12 : r1.2.2.1 < 58) (h1o : r1.2.2.2 < 58)
    (h20 : r2.1 < 58) (h21 : r2.2.1 < 58) (h22 : r2.2.2.1 < 58) (h2o : r2.2.2.2 < 58),
    (r1.2.2.2 = r2.2.2.2 ∨ typedSep ⟨r1.2.2.2, h1o⟩ ⟨r2.2.2.2, h2o⟩ = true) →
      typedSep ⟨r1.1, h10⟩ ⟨r2.1, h20⟩ = true ∨
      typedSep ⟨r1.2.1, h11⟩ ⟨r2.2.1, h21⟩ = true ∨
      typedSep ⟨r1.2.2.1, h12⟩ ⟨r2.2.2.1, h22⟩ = true

theorem row2Admiss_symm {r1 r2} (h : Row2Admiss r1 r2) : Row2Admiss r2 r1 := by
  rcases h with ⟨h10, h11, h1o, h20, h21, h2o, himp⟩
  refine ⟨h20, h21, h2o, h10, h11, h1o, fun hsep => ?_⟩
  have hsep' : r1.2.2 = r2.2.2 ∨ typedSep ⟨r1.2.2, h1o⟩ ⟨r2.2.2, h2o⟩ = true := by
    rcases hsep with heq | hts
    · exact Or.inl heq.symm
    · exact Or.inr (by rw [typedSep_symm]; exact hts)
  rcases himp hsep' with h0 | h1
  · exact Or.inl (by rw [typedSep_symm]; exact h0)
  · exact Or.inr (by rw [typedSep_symm]; exact h1)

theorem row3Admiss_symm {r1 r2} (h : Row3Admiss r1 r2) : Row3Admiss r2 r1 := by
  rcases h with ⟨h10, h11, h12, h1o, h20, h21, h22, h2o, himp⟩
  refine ⟨h20, h21, h22, h2o, h10, h11, h12, h1o, fun hsep => ?_⟩
  have hsep' : r1.2.2.2 = r2.2.2.2 ∨ typedSep ⟨r1.2.2.2, h1o⟩ ⟨r2.2.2.2, h2o⟩ = true := by
    rcases hsep with heq | hts
    · exact Or.inl heq.symm
    · exact Or.inr (by rw [typedSep_symm]; exact hts)
  rcases himp hsep' with h0 | h1 | h2
  · exact Or.inl (by rw [typedSep_symm]; exact h0)
  · exact Or.inr (Or.inl (by rw [typedSep_symm]; exact h1))
  · exact Or.inr (Or.inr (by rw [typedSep_symm]; exact h2))

theorem compileA_spec (cf : Nat → Nat) :
    ∀ (R : Rule2Bucket) (cs : List CompiledA),
      compileA cf R = some cs →
      (R = cs.map (fun x => (x.a, x.leaves.map (fun e => (e.c, e.ds))))) ∧
      (∀ x ∈ cs, x.a < 58 ∧ checkLeafInside x.leaves = true ∧ ∀ e ∈ x.leaves, LeafSound cf e) := by
  intro R
  induction R with
  | nil =>
    intro cs h; simp [compileA] at h; subst h
    exact ⟨rfl, fun x hx => by cases hx⟩
  | cons p tl ih =>
    rcases p with ⟨a, cl⟩
    intro cs h
    simp only [compileA] at h
    split at h
    · rename_i ha
      cases hcl : compileLeaves cf cl with
      | none => simp [hcl] at h
      | some ls =>
        cases hrest : compileA cf tl with
        | none => simp [hcl, hrest] at h
        | some cr =>
          simp only [hcl, hrest] at h
          split at h
          · rename_i hin
            injection h with hcs; subst hcs
            have ⟨hraw_l, hls⟩ := compileLeaves_spec cf cl ls hcl
            have ⟨hraw_t, hcr⟩ := ih cr hrest
            refine ⟨by simp [hraw_l, hraw_t], ?_⟩
            intro x hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨ha, hin, hls⟩
            · exact hcr x hx
          · cases h
    · cases h

theorem row2Admiss_of_leafPair {a1 a2 : Nat} (ha1 : a1 < 58) (ha2 : a2 < 58)
    {e1 e2 : LeafEntry} (hs1 : LeafSound tmustsep58 e1) (hs2 : LeafSound tmustsep58 e2)
    (hp : checkLeafPair e1 e2 = true) {o1 o2 : Nat} (ho1 : o1 ∈ e1.ds) (ho2 : o2 ∈ e2.ds) :
    Row2Admiss (a1, e1.c, o1) (a2, e2.c, o2) := by
  have ho1lt := hs1.2.1 o1 ho1
  have ho2lt := hs2.2.1 o2 ho2
  refine ⟨ha1, hs1.1, ho1lt, ha2, hs2.1, ho2lt, fun hbad => ?_⟩
  rcases leafPair_tmustsep_sep hs1 hs2 hp with hsep1 | hno
  · exact Or.inr hsep1
  · exfalso
    have ⟨hne, hts⟩ := hno o1 ho1 o2 ho2 ho1lt ho2lt
    rcases hbad with heq | htrue
    · exact hne heq
    · rw [htrue] at hts; exact Bool.noConfusion hts

theorem row3Admiss_of_leafPair {a1 b1 a2 b2 : Nat}
    (ha1 : a1 < 58) (hb1 : b1 < 58) (ha2 : a2 < 58) (hb2 : b2 < 58)
    {e1 e2 : LeafEntry} (hs1 : LeafSound tmustsep58 e1) (hs2 : LeafSound tmustsep58 e2)
    (hp : checkLeafPair e1 e2 = true) {o1 o2 : Nat} (ho1 : o1 ∈ e1.ds) (ho2 : o2 ∈ e2.ds) :
    Row3Admiss (a1, b1, e1.c, o1) (a2, b2, e2.c, o2) := by
  have ho1lt := hs1.2.1 o1 ho1
  have ho2lt := hs2.2.1 o2 ho2
  refine ⟨ha1, hb1, hs1.1, ho1lt, ha2, hb2, hs2.1, ho2lt, fun hbad => ?_⟩
  rcases leafPair_tmustsep_sep hs1 hs2 hp with hsep2 | hno
  · exact Or.inr (Or.inr hsep2)
  · exfalso
    have ⟨hne, hts⟩ := hno o1 ho1 o2 ho2 ho1lt ho2lt
    rcases hbad with heq | htrue
    · exact hne heq
    · rw [htrue] at hts; exact Bool.noConfusion hts

theorem leafInside_row2 {a : Nat} (ha : a < 58) :
    ∀ (ls : List LeafEntry),
      checkLeafInside ls = true →
      (∀ e ∈ ls, LeafSound tmustsep58 e) →
      ls.Pairwise (fun e1 e2 => ∀ r1 ∈ e1.ds.map (fun o => (a, e1.c, o)),
                                ∀ r2 ∈ e2.ds.map (fun o => (a, e2.c, o)), Row2Admiss r1 r2) := by
  intro ls
  induction ls with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons e es ih =>
    intro hin hls
    simp only [checkLeafInside, Bool.and_eq_true] at hin
    rw [List.pairwise_cons]
    refine ⟨?_, ih hin.2 (fun e' he' => hls e' (List.mem_cons_of_mem _ he'))⟩
    intro e2 he2 r1 hr1 r2 hr2
    rw [List.mem_map] at hr1 hr2
    rcases hr1 with ⟨o1, ho1, rfl⟩
    rcases hr2 with ⟨o2, ho2, rfl⟩
    exact row2Admiss_of_leafPair ha ha
      (hls e (List.mem_cons_self ..)) (hls e2 (List.mem_cons_of_mem _ he2))
      (List.all_eq_true.mp hin.1 e2 he2) ho1 ho2

theorem leafInside_row3 {a b : Nat} (ha : a < 58) (hb : b < 58) :
    ∀ (ls : List LeafEntry),
      checkLeafInside ls = true →
      (∀ e ∈ ls, LeafSound tmustsep58 e) →
      ls.Pairwise (fun e1 e2 => ∀ r1 ∈ e1.ds.map (fun o => (a, b, e1.c, o)),
                                ∀ r2 ∈ e2.ds.map (fun o => (a, b, e2.c, o)), Row3Admiss r1 r2) := by
  intro ls
  induction ls with
  | nil => intro _ _; exact List.Pairwise.nil
  | cons e es ih =>
    intro hin hls
    simp only [checkLeafInside, Bool.and_eq_true] at hin
    rw [List.pairwise_cons]
    refine ⟨?_, ih hin.2 (fun e' he' => hls e' (List.mem_cons_of_mem _ he'))⟩
    intro e2 he2 r1 hr1 r2 hr2
    rw [List.mem_map] at hr1 hr2
    rcases hr1 with ⟨o1, ho1, rfl⟩
    rcases hr2 with ⟨o2, ho2, rfl⟩
    exact row3Admiss_of_leafPair ha hb ha hb
      (hls e (List.mem_cons_self ..)) (hls e2 (List.mem_cons_of_mem _ he2))
      (List.all_eq_true.mp hin.1 e2 he2) ho1 ho2

theorem flatMap_map_eq {α β γ : Type} (L : List α) (f : α → β) (g : β → List γ) :
    (L.map f).flatMap g = L.flatMap (fun x => g (f x)) := by
  induction L with
  | nil => rfl
  | cons a tl ih => simp [List.map_cons, List.flatMap_cons, ih]

theorem checkRule2Bucket_pairwise {R : Rule2Bucket} (hR : checkRule2Bucket R = true) :
    (flatRule2 R).Pairwise Row2Admiss := by
  unfold checkRule2Bucket at hR
  cases hcomp : compileA tmustsep58 R with
  | none => simp [hcomp] at hR
  | some cs =>
    simp only [hcomp] at hR
    have ⟨hraw, hcs⟩ := compileA_spec tmustsep58 R cs hcomp
    rw [hraw]
    unfold flatRule2
    rw [flatMap_map_eq]
    apply pairwise_flatMap_cross
    · intro x hx
      have ⟨ha, hin, hls⟩ := hcs x hx
      dsimp only
      rw [flatMap_map_eq]
      apply pairwise_flatMap_cross
      · intro e he
        have hs := hls e he
        dsimp only
        rw [List.pairwise_map]
        refine List.Pairwise.imp (fun h => ?_) hs.2.2.1
        rcases h with ⟨h1, h2, hbit⟩
        rw [tmustsep58_testBit ⟨_, h1⟩ ⟨_, h2⟩, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbit
        refine ⟨ha, hs.1, h1, ha, hs.1, h2, fun hbad => ?_⟩
        exfalso
        rcases hbad with heq | hts
        · exact hbit.1 heq
        · rw [hts] at hbit; exact Bool.noConfusion hbit.2
      · exact leafInside_row2 ha x.leaves hin hls
    · clear hraw hcomp R
      induction cs with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        simp only [checkAInside, Bool.and_eq_true] at hR
        rw [List.pairwise_cons]
        refine ⟨?_, ih hR.2 (fun y hy => hcs y (List.mem_cons_of_mem _ hy))⟩
        intro y hy r1 hr1 r2 hr2
        have ⟨hxa, _, hxls⟩ := hcs x (List.mem_cons_self ..)
        have ⟨hya, _, hyls⟩ := hcs y (List.mem_cons_of_mem _ hy)
        dsimp only at hr1 hr2
        rw [flatMap_map_eq, List.mem_flatMap] at hr1 hr2
        rcases hr1 with ⟨e1, he1, hr1⟩
        rcases hr2 with ⟨e2, he2, hr2⟩
        dsimp only at hr1 hr2
        rw [List.mem_map] at hr1 hr2
        rcases hr1 with ⟨o1, ho1, rfl⟩
        rcases hr2 with ⟨o2, ho2, rfl⟩
        have hs1 := hxls e1 he1
        have hs2 := hyls e2 he2
        have hp := List.all_eq_true.mp hR.1 y hy
        simp only [checkAPair, Bool.or_eq_true] at hp
        rcases hp with hsepa | hcross
        · exact ⟨hxa, hs1.1, hs1.2.1 o1 ho1, hya, hs2.1, hs2.2.1 o2 ho2,
                 fun _ => Or.inl (tsepFast_sound (a := ⟨x.a, hxa⟩) (b := ⟨y.a, hya⟩) hsepa)⟩
        · exact row2Admiss_of_leafPair hxa hya hs1 hs2
            (List.all_eq_true.mp (List.all_eq_true.mp hcross e1 he1) e2 he2) ho1 ho2

theorem checkRule3Bucket_pairwise {R : Rule3Bucket} (hR : checkRule3Bucket R = true) :
    (flatRule3 R).Pairwise Row3Admiss := by
  unfold checkRule3Bucket at hR
  cases hcomp : compileAB tmustsep58 R with
  | none => simp [hcomp] at hR
  | some cs =>
    simp only [hcomp] at hR
    have ⟨hraw, hcs⟩ := compileAB_spec tmustsep58 R cs hcomp
    rw [hraw]
    unfold flatRule3
    rw [flatMap_map_eq]
    apply pairwise_flatMap_cross
    · intro x hx
      have ⟨ha, hb, hin, hls⟩ := hcs x hx
      dsimp only
      rw [flatMap_map_eq]
      apply pairwise_flatMap_cross
      · intro e he
        have hs := hls e he
        dsimp only
        rw [List.pairwise_map]
        refine List.Pairwise.imp (fun h => ?_) hs.2.2.1
        rcases h with ⟨h1, h2, hbit⟩
        rw [tmustsep58_testBit ⟨_, h1⟩ ⟨_, h2⟩, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hbit
        refine ⟨ha, hb, hs.1, h1, ha, hb, hs.1, h2, fun hbad => ?_⟩
        exfalso
        rcases hbad with heq | hts
        · exact hbit.1 heq
        · rw [hts] at hbit; exact Bool.noConfusion hbit.2
      · exact leafInside_row3 ha hb x.leaves hin hls
    · clear hraw hcomp R
      induction cs with
      | nil => exact List.Pairwise.nil
      | cons x xs ih =>
        simp only [checkABInside, Bool.and_eq_true] at hR
        rw [List.pairwise_cons]
        refine ⟨?_, ih hR.2 (fun y hy => hcs y (List.mem_cons_of_mem _ hy))⟩
        intro y hy r1 hr1 r2 hr2
        have ⟨hxa, hxb, _, hxls⟩ := hcs x (List.mem_cons_self ..)
        have ⟨hya, hyb, _, hyls⟩ := hcs y (List.mem_cons_of_mem _ hy)
        dsimp only at hr1 hr2
        rw [flatMap_map_eq, List.mem_flatMap] at hr1 hr2
        rcases hr1 with ⟨e1, he1, hr1⟩
        rcases hr2 with ⟨e2, he2, hr2⟩
        dsimp only at hr1 hr2
        rw [List.mem_map] at hr1 hr2
        rcases hr1 with ⟨o1, ho1, rfl⟩
        rcases hr2 with ⟨o2, ho2, rfl⟩
        have hs1 := hxls e1 he1
        have hs2 := hyls e2 he2
        have hp := List.all_eq_true.mp hR.1 y hy
        simp only [checkABPair, Bool.or_eq_true] at hp
        rcases hp with (hsepa | hsepb) | hcross
        · exact ⟨hxa, hxb, hs1.1, hs1.2.1 o1 ho1, hya, hyb, hs2.1, hs2.2.1 o2 ho2,
                 fun _ => Or.inl (tsepFast_sound (a := ⟨x.a, hxa⟩) (b := ⟨y.a, hya⟩) hsepa)⟩
        · exact ⟨hxa, hxb, hs1.1, hs1.2.1 o1 ho1, hya, hyb, hs2.1, hs2.2.1 o2 ho2,
                 fun _ => Or.inr (Or.inl (tsepFast_sound (a := ⟨x.b, hxb⟩) (b := ⟨y.b, hyb⟩) hsepb))⟩
        · exact row3Admiss_of_leafPair hxa hxb hya hyb hs1 hs2
            (List.all_eq_true.mp (List.all_eq_true.mp hcross e1 he1) e2 he2) ho1 ho2

theorem applyRule2Bucket {n d0 d1 : Nat} {w0 w1 : Ty → Nat}
    (h0 : HasRealisation n d0 w0) (h1 : HasRealisation n d1 w1)
    (R : Rule2Bucket) (hR : checkRule2Bucket R = true) :
    HasRealisation n (d0 + d1) (evalRule2Bucket R w0 w1) := by
  rcases h0 with ⟨R0, hR0⟩; rcases h1 with ⟨R1, hR1⟩
  have hpwAll : (flatRule2 R).Pairwise Row2Admiss := checkRule2Bucket_pairwise hR
  let blk (r : Nat × Nat × Nat) : List (Fin (d0 + d1) → Fin n) :=
    prod2 (if h0 : r.1 < 58 then R0.cell ⟨r.1, h0⟩ else [])
          (if h1 : r.2.1 < 58 then R1.cell ⟨r.2.1, h1⟩ else []) concat2
  have hblk_indep : ∀ r, PairwiseApart (powConf n (d0 + d1)) (blk r) := by
    intro r
    apply pairwiseApart_prod2_concat
    · split; exact R0.hindep _; exact List.Pairwise.nil
    · split; exact R1.hindep _; exact List.Pairwise.nil
  have hblk_cross : ∀ r1 r2, Row2Admiss r1 r2 →
      (∀ (h1o : r1.2.2 < 58) (h2o : r2.2.2 < 58),
        r1.2.2 = r2.2.2 ∨ typedSep ⟨r1.2.2, h1o⟩ ⟨r2.2.2, h2o⟩ = true) →
      CrossApart (powConf n (d0 + d1)) (blk r1) (blk r2) := by
    intro r1 r2 hadm hcond
    rcases hadm with ⟨h10, h11, h1o, h20, h21, h2o, himp⟩
    rcases himp (hcond h1o h2o) with hs0 | hs1
    · dsimp only [blk]; simp only [h10, h11, h20, h21, dite_true]
      exact crossApart_prod2_left (R0.hsep _ _ hs0)
    · dsimp only [blk]; simp only [h10, h11, h20, h21, dite_true]
      exact crossApart_prod2_right (R1.hsep _ _ hs1)
  let res : Realisation n (d0 + d1) := {
    cell := fun a => ((flatRule2 R).filter (fun r => r.2.2 == a.val)).flatMap blk
    hindep := fun a => by
      have hf : ((flatRule2 R).filter (fun r => r.2.2 == a.val)).Pairwise Row2Admiss :=
        List.Pairwise.filter _ hpwAll
      apply pairwise_flatMap_cross (fun r _ => hblk_indep r)
      have hmem : ∀ r ∈ (flatRule2 R).filter (fun r => r.2.2 == a.val), r.2.2 = a.val := by
        intro r hr; rw [List.mem_filter, beq_iff_eq] at hr; exact hr.2
      generalize (flatRule2 R).filter (fun r => r.2.2 == a.val) = L at hf hmem ⊢
      induction L with
      | nil => exact List.Pairwise.nil
      | cons r tl ih =>
        rw [List.pairwise_cons] at hf ⊢
        refine ⟨?_, ih hf.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))⟩
        intro r2 hr2
        have he1 := hmem r (List.mem_cons_self ..)
        have he2 := hmem r2 (List.mem_cons_of_mem _ hr2)
        exact hblk_cross r r2 (hf.1 r2 hr2) (fun _ _ => Or.inl (he1.trans he2.symm))
    hsep := fun a b hab => by
      intro x hx y hy
      rw [List.mem_flatMap] at hx hy
      rcases hx with ⟨r1, hr1, hx1⟩
      rcases hy with ⟨r2, hr2, hy2⟩
      rw [List.mem_filter, beq_iff_eq] at hr1 hr2
      have hne_ab : a.val ≠ b.val := by
        intro heq
        have heqF : a = b := Fin.ext heq
        subst heqF
        rw [typedSep_irrefl] at hab
        exact Bool.noConfusion hab
      have hne_r : r1 ≠ r2 := by intro h; subst h; exact hne_ab (hr1.2.symm.trans hr2.2)
      have hadm : Row2Admiss r1 r2 :=
        pairwise_to_ne (fun _ _ h => row2Admiss_symm h) hpwAll r1 hr1.1 r2 hr2.1 hne_r
      have hcr : CrossApart (powConf n (d0 + d1)) (blk r1) (blk r2) :=
        hblk_cross r1 r2 hadm (fun h1o h2o => Or.inr (by
          have ha' : (⟨r1.2.2, h1o⟩ : Ty) = a := Fin.ext hr1.2
          have hb' : (⟨r2.2.2, h2o⟩ : Ty) = b := Fin.ext hr2.2
          rw [ha', hb']; exact hab))
      exact hcr x hx1 y hy2
  }
  refine ⟨res, fun a => ?_⟩
  change (((flatRule2 R).filter (fun r => r.2.2 == a.val)).flatMap blk).length = evalRule2Bucket R w0 w1 a
  rw [length_flatMap_eq_foldl, evalRule2Bucket_eq_flat]
  congr 1
  funext acc r
  congr 1
  dsimp only [blk]
  rw [prod2_length]
  have hl0 : (if h0 : r.1 < 58 then R0.cell ⟨r.1, h0⟩ else []).length =
             if h0 : r.1 < 58 then w0 ⟨r.1, h0⟩ else 0 := by split <;> simp [hR0]
  have hl1 : (if h1 : r.2.1 < 58 then R1.cell ⟨r.2.1, h1⟩ else []).length =
             if h1 : r.2.1 < 58 then w1 ⟨r.2.1, h1⟩ else 0 := by split <;> simp [hR1]
  rw [hl0, hl1]

theorem applyRule3Bucket {n d0 d1 d2 : Nat} {w0 w1 w2 : Ty → Nat}
    (h0 : HasRealisation n d0 w0) (h1 : HasRealisation n d1 w1) (h2 : HasRealisation n d2 w2)
    (R : Rule3Bucket) (hR : checkRule3Bucket R = true) :
    HasRealisation n (d0 + d1 + d2) (evalRule3Bucket R w0 w1 w2) := by
  rcases h0 with ⟨R0, hR0⟩; rcases h1 with ⟨R1, hR1⟩; rcases h2 with ⟨R2, hR2⟩
  have hpwAll : (flatRule3 R).Pairwise Row3Admiss := checkRule3Bucket_pairwise hR
  let blk (r : Nat × Nat × Nat × Nat) : List (Fin (d0 + d1 + d2) → Fin n) :=
    prod2 (prod2 (if h0 : r.1 < 58 then R0.cell ⟨r.1, h0⟩ else [])
                 (if h1 : r.2.1 < 58 then R1.cell ⟨r.2.1, h1⟩ else []) concat2)
          (if h2 : r.2.2.1 < 58 then R2.cell ⟨r.2.2.1, h2⟩ else []) concat2
  have hblk_indep : ∀ r, PairwiseApart (powConf n (d0 + d1 + d2)) (blk r) := by
    intro r
    apply pairwiseApart_prod2_concat
    · apply pairwiseApart_prod2_concat
      · split; exact R0.hindep _; exact List.Pairwise.nil
      · split; exact R1.hindep _; exact List.Pairwise.nil
    · split; exact R2.hindep _; exact List.Pairwise.nil
  have hblk_cross : ∀ r1 r2, Row3Admiss r1 r2 →
      (∀ (h1o : r1.2.2.2 < 58) (h2o : r2.2.2.2 < 58),
        r1.2.2.2 = r2.2.2.2 ∨ typedSep ⟨r1.2.2.2, h1o⟩ ⟨r2.2.2.2, h2o⟩ = true) →
      CrossApart (powConf n (d0 + d1 + d2)) (blk r1) (blk r2) := by
    intro r1 r2 hadm hcond
    rcases hadm with ⟨h10, h11, h12, h1o, h20, h21, h22, h2o, himp⟩
    rcases himp (hcond h1o h2o) with hs0 | hs1 | hs2
    · dsimp only [blk]; simp only [h10, h11, h12, h20, h21, h22, dite_true]
      exact crossApart_prod2_left (crossApart_prod2_left (R0.hsep _ _ hs0))
    · dsimp only [blk]; simp only [h10, h11, h12, h20, h21, h22, dite_true]
      exact crossApart_prod2_left (crossApart_prod2_right (R1.hsep _ _ hs1))
    · dsimp only [blk]; simp only [h10, h11, h12, h20, h21, h22, dite_true]
      exact crossApart_prod2_right (R2.hsep _ _ hs2)
  let res : Realisation n (d0 + d1 + d2) := {
    cell := fun a => ((flatRule3 R).filter (fun r => r.2.2.2 == a.val)).flatMap blk
    hindep := fun a => by
      have hf : ((flatRule3 R).filter (fun r => r.2.2.2 == a.val)).Pairwise Row3Admiss :=
        List.Pairwise.filter _ hpwAll
      apply pairwise_flatMap_cross (fun r _ => hblk_indep r)
      have hmem : ∀ r ∈ (flatRule3 R).filter (fun r => r.2.2.2 == a.val), r.2.2.2 = a.val := by
        intro r hr; rw [List.mem_filter, beq_iff_eq] at hr; exact hr.2
      generalize (flatRule3 R).filter (fun r => r.2.2.2 == a.val) = L at hf hmem ⊢
      induction L with
      | nil => exact List.Pairwise.nil
      | cons r tl ih =>
        rw [List.pairwise_cons] at hf ⊢
        refine ⟨?_, ih hf.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))⟩
        intro r2 hr2
        have he1 := hmem r (List.mem_cons_self ..)
        have he2 := hmem r2 (List.mem_cons_of_mem _ hr2)
        exact hblk_cross r r2 (hf.1 r2 hr2) (fun _ _ => Or.inl (he1.trans he2.symm))
    hsep := fun a b hab => by
      intro x hx y hy
      rw [List.mem_flatMap] at hx hy
      rcases hx with ⟨r1, hr1, hx1⟩
      rcases hy with ⟨r2, hr2, hy2⟩
      rw [List.mem_filter, beq_iff_eq] at hr1 hr2
      have hne_ab : a.val ≠ b.val := by
        intro heq
        have heqF : a = b := Fin.ext heq
        subst heqF
        rw [typedSep_irrefl] at hab
        exact Bool.noConfusion hab
      have hne_r : r1 ≠ r2 := by intro h; subst h; exact hne_ab (hr1.2.symm.trans hr2.2)
      have hadm : Row3Admiss r1 r2 :=
        pairwise_to_ne (fun _ _ h => row3Admiss_symm h) hpwAll r1 hr1.1 r2 hr2.1 hne_r
      have hcr : CrossApart (powConf n (d0 + d1 + d2)) (blk r1) (blk r2) :=
        hblk_cross r1 r2 hadm (fun h1o h2o => Or.inr (by
          have ha' : (⟨r1.2.2.2, h1o⟩ : Ty) = a := Fin.ext hr1.2
          have hb' : (⟨r2.2.2.2, h2o⟩ : Ty) = b := Fin.ext hr2.2
          rw [ha', hb']; exact hab))
      exact hcr x hx1 y hy2
  }
  refine ⟨res, fun a => ?_⟩
  change (((flatRule3 R).filter (fun r => r.2.2.2 == a.val)).flatMap blk).length = evalRule3Bucket R w0 w1 w2 a
  rw [length_flatMap_eq_foldl, evalRule3Bucket_eq_flat]
  congr 1
  funext acc r
  congr 1
  dsimp only [blk]
  rw [prod2_length, prod2_length]
  have hl0 : (if h0 : r.1 < 58 then R0.cell ⟨r.1, h0⟩ else []).length =
             if h0 : r.1 < 58 then w0 ⟨r.1, h0⟩ else 0 := by split <;> simp [hR0]
  have hl1 : (if h1 : r.2.1 < 58 then R1.cell ⟨r.2.1, h1⟩ else []).length =
             if h1 : r.2.1 < 58 then w1 ⟨r.2.1, h1⟩ else 0 := by split <;> simp [hR1]
  have hl2 : (if h2 : r.2.2.1 < 58 then R2.cell ⟨r.2.2.1, h2⟩ else []).length =
             if h2 : r.2.2.1 < 58 then w2 ⟨r.2.2.1, h2⟩ else 0 := by split <;> simp [hR2]
  rw [hl0, hl1, hl2]

/-! ### 9. Ultra-Fast Single-Pass 58-Vector Verification Helper -/

def checkVec58Eq (f g : Ty → Nat) : Bool :=
  checkAllLoop (fun k => if h : k < 58 then f ⟨k, h⟩ == g ⟨k, h⟩ else false) 58

theorem checkVec58Eq_sound {f g : Ty → Nat} (h : checkVec58Eq f g = true) :
    ∀ a : Ty, f a = g a := by
  intro a
  have ha := checkAll58_sound h a
  simp only [a.isLt, dite_true, beq_iff_eq] at ha
  exact ha

end C11C13
