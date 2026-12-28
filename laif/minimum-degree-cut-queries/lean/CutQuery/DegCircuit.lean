import CutQuery.Separation
import CutQuery.SimpleMod4

/-!
# The coherent degree evaluation with four cut queries modulo 4

For a simple graph `A` and a vertex `u`, an explicit `4`-query algorithm with answers modulo `4` (`N = 4`)
maps `|0, u, 0, 0⟩` to `|0, u, 3, deg u⟩`. The registers are the query set `X ∈ {0,1}^n`, the vertex `u`, a
counter `p ∈ Z_4` selecting the label of the query, and an output register `D ∈ Z_{n+1}`.

The queries at `p = 0, 1` multiply the uniform superposition over `X` by `i^{cut(X ∪ u) - cut(X \ u)}
= i^{deg u} (-1)^{e(u, X)}`; a Hadamard transform turns this into the neighbourhood of `u`, the register `D` is
increased by its size, and the first half is undone by the queries at `p = 2, 3`.
-/

open Finset
open scoped Kronecker

namespace CutQuery

local notation "ω" => ZMod.stdAddChar

/-! ## The Hadamard transform -/

/-- The sign `(-1)^b`. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

/-- The Hadamard transform on `n` bits. -/
noncomputable def had (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun X Y => kappa n 2 * ∏ j, sgn (X j && Y j)

theorem had_comm (X Y : Fin n → Bool) : had n X Y = had n Y X := by
  simp only [had, Matrix.of_apply, Bool.and_comm]

theorem had_mul_had (X X' : Fin n → Bool) :
    ∑ Y, had n X Y * had n Y X' = if X = X' then 1 else 0 := by
  classical
  have h1 : ∀ Y, had n X Y * had n Y X' = kappa n 2 * kappa n 2 * ∏ j, (sgn (X j && Y j) * sgn (Y j && X' j)) := by
    intro Y
    simp only [had, Matrix.of_apply, prod_mul_distrib]
    ring
  simp_rw [h1]
  rw [← mul_sum]
  have hp := Finset.prod_univ_sum (fun _ : Fin n => (univ : Finset Bool))
    (fun j y => sgn (X j && y) * sgn (y && X' j))
  rw [Fintype.piFinset_univ] at hp
  rw [← hp]
  have hf : ∀ j : Fin n, ∑ y : Bool, sgn (X j && y) * sgn (y && X' j) = if X j = X' j then 2 else 0 := by
    intro j
    rw [Fintype.sum_bool]
    cases hx : X j <;> cases hx' : X' j <;> norm_num [sgn]
  simp_rw [hf]
  rw [kappa_mul_self]
  by_cases h : X = X'
  · subst h
    simp [prod_const]
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    rw [prod_eq_zero (mem_univ j) (if_neg hj), if_neg h]
    simp

theorem star_had : star (had n) = had n := by
  ext X Y
  rw [Matrix.star_apply, had_comm]
  simp only [had, Matrix.of_apply, Complex.star_def, map_mul, map_prod]
  congr 1
  · exact star_kappa
  · refine prod_congr rfl fun j _ => ?_
    cases X j <;> cases Y j <;> simp [sgn]

theorem had_mem : had n ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_had]
  ext X X'
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact had_mul_had X X'

/-- A column of the Hadamard matrix is sent to the basis vector: `H (H e_a) = e_a`. -/
theorem had_apply_col (a X : Fin n → Bool) : ∑ Y, had n X Y * had n Y a = if X = a then 1 else 0 :=
  had_mul_had X a

/-! ## Gates on the full register -/

/-- The register `(u, p, D)`. -/
abbrev Rg (n : ℕ) := Fin n × Fin 4 × ZMod (n + 1)

/-- The full register: the query set and `(u, p, D)`. -/
abbrev Sg (n : ℕ) := (Fin n → Bool) × Rg n

/-- The Hadamard transform on the query set. -/
noncomputable def hadG (n : ℕ) : Matrix.unitaryGroup (Sg n) ℂ :=
  ⟨had n ⊗ₖ (1 : Matrix (Rg n) (Rg n) ℂ), kron_mem had_mem (one_mem _)⟩

theorem hadG_apply (v : Sg n → ℂ) (X : Fin n → Bool) (r : Rg n) :
    ((hadG n : Matrix (Sg n) (Sg n) ℂ).mulVec v) (X, r) = ∑ Y, had n X Y * v (Y, r) :=
  kron_left_apply _ _ _ _

/-- A permutation gate: `(P v) s = v (π s)`. -/
noncomputable def permG {S : Type*} [Fintype S] [DecidableEq S] (π : Equiv.Perm S) :
    Matrix.unitaryGroup S ℂ :=
  ⟨Matrix.of fun s s' => if s' = π s then 1 else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.star_apply, Matrix.of_apply]
    rw [sum_eq_single (π a)]
    · simp only [if_true, one_mul]
      by_cases h : a = b
      · subst h; simp
      · have : ¬ (π a = π b) := fun h' => h (π.injective h')
        simp [h, this]
    · intro s _ hs
      simp [hs]
    · simp⟩

theorem permG_apply {S : Type*} [Fintype S] [DecidableEq S] (π : Equiv.Perm S) (v : S → ℂ) (s : S) :
    ((permG π : Matrix S S ℂ).mulVec v) s = v (π s) := by
  simp only [permG, Matrix.mulVec, dotProduct, Matrix.of_apply]
  rw [sum_eq_single (π s)]
  · simp
  · intro s' _ hs'
    simp [hs']
  · simp

/-! ## Cut and degree around a vertex -/

variable {n : ℕ}

/-- The weight of the unordered pair `{a, b}` (zero if `a = b`). -/
def wt (A : Weights n) (a b : Fin n) : ℤ :=
  if h : a < b then A ⟨(a, b), h⟩ else if h : b < a then A ⟨(b, a), h⟩ else 0

theorem wt_comm (A : Weights n) (a b : Fin n) (hab : a ≠ b) : wt A a b = wt A b a := by
  unfold wt
  rcases lt_or_gt_of_ne hab with h | h
  · simp [h, not_lt.mpr h.le]
  · simp [h, not_lt.mpr h.le]

theorem wt_edge (A : Weights n) (e : Edge n) : wt A e.1.1 e.1.2 = A e := by
  have h : e.1.1 < e.1.2 := e.2
  simp [wt, h]

/-- The sum over the edges at `u` of the weight times a function of the other endpoint. -/
theorem touch_sum (A : Weights n) (u : Fin n) (φ : Fin n → ℤ) :
    ∑ e : Edge n, (if e.1.1 = u ∨ e.1.2 = u then
        A e * φ (if e.1.1 = u then e.1.2 else e.1.1) else 0)
      = ∑ j ∈ univ.erase u, wt A j u * φ j := by
  classical
  let g : Fin n → Fin n → ℤ := fun a b =>
    wt A a b * (if a = u then φ b else if b = u then φ a else 0)
  have hsym : ∀ a b, a ≠ b → g a b = g b a := by
    intro a b hab
    simp only [g]
    rw [wt_comm A a b hab]
    by_cases h1 : a = u
    · have : b ≠ u := fun h => hab (h1.trans h.symm)
      simp [h1, this]
    · by_cases h2 : b = u
      · simp [h1, h2]
      · simp [h1, h2]
  have h := degree_of_symm g hsym u
  have hl : degree (fun e : Edge n => g e.1.1 e.1.2) u
      = ∑ e : Edge n, (if e.1.1 = u ∨ e.1.2 = u then
        A e * φ (if e.1.1 = u then e.1.2 else e.1.1) else 0) := by
    unfold degree
    refine sum_congr rfl fun e _ => ?_
    by_cases ht : e.1.1 = u ∨ e.1.2 = u
    · simp only [ht, or_self, ↓reduceIte, g, wt_edge]
      rcases ht with h1 | h2
      · simp [h1]
      · have hlt : e.1.1 < e.1.2 := e.2
        have : e.1.1 ≠ u := fun h' => absurd (h'.trans h2.symm) hlt.ne
        simp [this, h2]
    · simp [ht]
  rw [← hl, h]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≠ u := (mem_erase.mp hj).1
  simp [g, hj']

theorem crosses_diff (u : Fin n) (Y : Fin n → Bool) (e : Edge n) :
    crosses (Function.update Y u true) e - crosses (Function.update Y u false) e
      = if e.1.1 = u ∨ e.1.2 = u then 1 - 2 * bitZ (Y (if e.1.1 = u then e.1.2 else e.1.1)) else 0 := by
  have hlt : e.1.1 < e.1.2 := e.2
  have hne : e.1.1 ≠ e.1.2 := hlt.ne
  by_cases h1 : e.1.1 = u
  · have h2 : e.1.2 ≠ u := fun h => hne (h1.trans h.symm)
    simp only [crosses, h1, h2, ↓reduceIte, true_or, Function.update_self, Function.update_of_ne h2, ne_eq]
    cases Y e.1.2 <;> simp [bitZ]
  · by_cases h2 : e.1.2 = u
    · simp only [crosses, h1, h2, ↓reduceIte, or_true, Function.update_self, Function.update_of_ne h1, ne_eq]
      cases Y e.1.1 <;> simp [bitZ]
    · simp [crosses, h1, h2, Function.update_of_ne h1, Function.update_of_ne h2]

/-- `cut(X ∪ u) - cut(X \ u) = deg u - 2 e(u, X)`. -/
theorem cut_diff (A : Weights n) (u : Fin n) (Y : Fin n → Bool) :
    cut A (Function.update Y u true) - cut A (Function.update Y u false)
      = degree A u - 2 * ∑ j ∈ univ.erase u, wt A j u * bitZ (Y j) := by
  classical
  unfold cut
  rw [← sum_sub_distrib]
  have h1 : ∀ e : Edge n, A e * crosses (Function.update Y u true) e - A e * crosses (Function.update Y u false) e
      = (if e.1.1 = u ∨ e.1.2 = u then A e else 0)
        - 2 * (if e.1.1 = u ∨ e.1.2 = u then A e * bitZ (Y (if e.1.1 = u then e.1.2 else e.1.1)) else 0) := by
    intro e
    rw [← mul_sub, crosses_diff]
    split_ifs <;> ring
  simp_rw [h1]
  rw [sum_sub_distrib, ← mul_sum, touch_sum A u (fun j => bitZ (Y j))]
  rfl

/-! ## Simple graphs -/

/-- The neighbourhood of `u`, as a vector of bits. -/
def nbr (A : Weights n) (u : Fin n) : Fin n → Bool := fun j => decide (j ≠ u ∧ wt A j u = 1)

/-- The phase `exp(2 π i t / 4)`. -/
noncomputable def ph4 (t : ℤ) : ℂ := ω ((t : ℤ) : ZMod 4)

theorem wt_simple (hA : IsSimple A) (a b : Fin n) : wt A a b = 0 ∨ wt A a b = 1 := by
  unfold wt
  split_ifs
  · exact hA _
  · exact hA _
  · exact Or.inl rfl

theorem sum_wt_erase (hA : IsSimple A) (u : Fin n) (f : Fin n → ℤ) :
    ∑ j ∈ univ.erase u, wt A j u * f j = ∑ j, (if nbr A u j = true then f j else 0) := by
  classical
  rw [← add_sum_erase univ _ (mem_univ u)]
  have h0 : (if nbr A u u = true then f u else 0) = 0 := by simp [nbr]
  rw [h0, zero_add]
  refine sum_congr rfl fun j hj => ?_
  have hj' : j ≠ u := (mem_erase.mp hj).1
  rcases wt_simple hA j u with h | h
  · simp [nbr, hj', h]
  · simp [nbr, hj', h]

theorem degree_eq_card (hA : IsSimple A) (u : Fin n) :
    degree A u = ((univ.filter fun j => nbr A u j = true).card : ℤ) := by
  classical
  have h := touch_sum A u (fun _ => 1)
  have hd : degree A u = ∑ e : Edge n, (if e.1.1 = u ∨ e.1.2 = u then A e * 1 else 0) := by
    unfold degree
    simp
  rw [hd, h, sum_wt_erase hA u (fun _ => 1)]
  simp [sum_boole]

theorem sg_neg_natCast (k : ℕ) : sg (-(k : ℤ)) = (-1 : ℂ) ^ k := by
  rcases Nat.even_or_odd' k with ⟨r, rfl | rfl⟩
  · rw [sg_even ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mpr ⟨-r, by push_cast; ring⟩)]
    rw [pow_mul]
    norm_num
  · rw [sg_odd]
    · rw [pow_succ, pow_mul]
      norm_num
    · intro h
      have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h
      omega

theorem prod_sgn_eq (b : Fin n → Bool) : ∏ j, sgn (b j) = (-1 : ℂ) ^ (univ.filter fun j => b j = true).card := by
  classical
  have : ∀ j, sgn (b j) = if b j = true then (-1 : ℂ) else 1 := fun j => rfl
  simp_rw [this]
  rw [prod_ite, prod_const, prod_const_one, mul_one]

/-- The phase picked up by the two first queries. -/
theorem phase_diff (hA : IsSimple A) (u : Fin n) (Y : Fin n → Bool) :
    ph4 (cut A (Function.update Y u true) - cut A (Function.update Y u false))
      = ph4 (degree A u) * ∏ j, sgn (nbr A u j && Y j) := by
  classical
  rw [cut_diff, sum_wt_erase hA u (fun j => bitZ (Y j)), prod_sgn_eq]
  set m : ℕ := (univ.filter fun j => (nbr A u j && Y j) = true).card with hm
  have hmz : (∑ j, if nbr A u j = true then bitZ (Y j) else 0) = (m : ℤ) := by
    rw [hm, ← sum_boole]
    push_cast
    refine sum_congr rfl fun j _ => ?_
    cases nbr A u j <;> cases Y j <;> simp [bitZ]
  rw [hmz]
  have e : degree A u - 2 * (m : ℤ) = degree A u + 2 * (-(m : ℤ)) := by ring
  rw [e]
  unfold ph4
  rw [Int.cast_add, AddChar.map_add_eq_mul, ← sg_neg_natCast]
  rfl

/-! ## The circuit -/

section Circuit

variable [NeZero n]

/-- `(X, (u, (p, D))) ↦ (X, (u, (p - 1, D)))`. -/
def shiftP (n : ℕ) : Equiv.Perm (Sg n) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.subRight 1) (Equiv.refl _)))

/-- The size of a set of vertices, in `Z_{n+1}`. -/
def popC (X : Fin n → Bool) : ZMod (n + 1) := ((univ.filter fun j => X j = true).card : ZMod (n + 1))

/-- `(X, (u, (p, D))) ↦ (X, (u, (p, D - |X|)))`. -/
def addP (n : ℕ) : Equiv.Perm (Sg n) where
  toFun s := (s.1, (s.2.1, (s.2.2.1, s.2.2.2 - popC s.1)))
  invFun s := (s.1, (s.2.1, (s.2.2.1, s.2.2.2 + popC s.1)))
  left_inv s := by simp
  right_inv s := by simp

/-- The four-query algorithm computing the degree of `u`. -/
noncomputable def degAlg (u : Fin n) : QAlg n 4 (Sg n) where
  x s := Function.update s.1 s.2.1 (decide (s.2.2.1 = 0 ∨ s.2.2.1 = 2))
  z s := if s.2.2.1 = 0 ∨ s.2.2.1 = 3 then 1 else -1
  U := ![hadG n, permG (shiftP n), permG (shiftP n) * hadG n * permG (addP n) * hadG n,
    permG (shiftP n), hadG n]
  init := (fun _ => false, (u, (0, 0)))
  out s := (s.2.2.2.val : ℤ)

variable (u : Fin n) (A : Weights n)

theorem degAlg_phase (s : Sg n) :
    (degAlg u).phase 4 A s = ph4 ((if s.2.2.1 = 0 ∨ s.2.2.1 = 3 then 1 else -1) *
      cut A (Function.update s.1 s.2.1 (decide (s.2.2.1 = 0 ∨ s.2.2.1 = 2)))) := by
  have hNe : NeZero 4 := ⟨by norm_num⟩
  rw [QAlg.phase_eq_char]
  rfl

/-- The register `(u, 0, 0)` after the first Hadamard transform. -/
theorem degAlg_state0 (t : 0 ≤ 4) :
    (degAlg u).state 4 A 0 t = fun s => if s.2 = (u, (0, 0)) then kappa n 2 else 0 := by
  have hNe : NeZero 4 := ⟨by norm_num⟩
  funext ⟨X, r⟩
  change ((hadG n : Matrix (Sg n) (Sg n) ℂ).mulVec (Pi.single (fun _ => false, (u, (0, 0))) 1)) (X, r) = _
  rw [hadG_apply]
  rw [sum_eq_single (fun _ => false)]
  · by_cases hr : r = (u, (0, 0))
    · simp [hr, had, sgn]
    · simp [Pi.single_apply, hr]
  · intro Y _ hY
    have : (Y, r) ≠ ((fun _ => false : Fin n → Bool), (u, ((0 : Fin 4), (0 : ZMod (n + 1))))) := fun h =>
      hY (congrArg Prod.fst h)
    simp [Pi.single_apply, this]
  · simp

theorem shiftP_apply (s : Sg n) : shiftP n s = (s.1, (s.2.1, (s.2.2.1 - 1, s.2.2.2))) := rfl

theorem degAlg_state1 :
    (degAlg u).state 4 A 1 (by norm_num) = fun s =>
      if s.2 = (u, (1, 0)) then kappa n 2 * ph4 (cut A (Function.update s.1 u true)) else 0 := by
  funext ⟨X, u', p, D⟩
  change ((permG (shiftP n) : Matrix (Sg n) (Sg n) ℂ).mulVec
    fun s => (degAlg u).phase 4 A s * (degAlg u).state 4 A 0 (by norm_num) s) (X, u', p, D) = _
  rw [permG_apply, degAlg_state0, shiftP_apply, degAlg_phase]
  have hp : (p - 1 = 0) ↔ (p = 1) := sub_eq_zero
  by_cases h : (u', (p, D)) = (u, ((1 : Fin 4), (0 : ZMod (n + 1))))
  · obtain ⟨rfl, rfl, rfl⟩ : u' = u ∧ p = 1 ∧ D = 0 := by simpa [Prod.ext_iff] using h
    simp only [ph4]
    simp
    exact mul_comm _ _
  · have h2 : ¬ ((u', (p - 1, D)) = (u, ((0 : Fin 4), (0 : ZMod (n + 1))))) := by
      intro h'
      apply h
      obtain ⟨h1, h3⟩ := Prod.mk.inj h'
      obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      exact Prod.ext h1 (Prod.ext (hp.mp h4) h5)
    dsimp only
    rw [if_neg h2, if_neg h, mul_zero]

theorem w1_eq (hA : IsSimple A) (Y : Fin n → Bool) (r : Rg n) :
    (degAlg u).phase 4 A (Y, r) * (degAlg u).state 4 A 1 (by norm_num) (Y, r)
      = if r = (u, (1, 0)) then ph4 (degree A u) * had n Y (nbr A u) else 0 := by
  rw [degAlg_state1, degAlg_phase]
  by_cases h : r = (u, ((1 : Fin 4), (0 : ZMod (n + 1))))
  · subst h
    simp only [if_true]
    have e1 : ph4 ((if (1 : Fin 4) = 0 ∨ (1 : Fin 4) = 3 then 1 else -1) *
        cut A (Function.update Y u (decide ((1 : Fin 4) = 0 ∨ (1 : Fin 4) = 2)))) = ph4 (-cut A (Function.update Y u false)) := by
      congr 1
      simp
    rw [e1]
    have e2 : ph4 (cut A (Function.update Y u true)) * ph4 (-cut A (Function.update Y u false))
        = ph4 (cut A (Function.update Y u true) - cut A (Function.update Y u false)) := by
      unfold ph4
      rw [← AddChar.map_add_eq_mul]
      congr 1
      push_cast
      ring
    have e3 : ph4 (-cut A (Function.update Y u false)) * (kappa n 2 * ph4 (cut A (Function.update Y u true)))
        = kappa n 2 * (ph4 (cut A (Function.update Y u true)) * ph4 (-cut A (Function.update Y u false))) := by ring
    rw [e3, e2, phase_diff hA]
    simp only [had, Matrix.of_apply]
    simp_rw [Bool.and_comm (nbr A u _)]
    ring
  · simp [h]

/-- The vector after the second query. -/
noncomputable def w1 : Sg n → ℂ := fun s => (degAlg u).phase 4 A s * (degAlg u).state 4 A 1 (by norm_num) s

theorem hadG_w1 (hA : IsSimple A) (X : Fin n → Bool) (r : Rg n) :
    ((hadG n : Matrix (Sg n) (Sg n) ℂ).mulVec (w1 u A)) (X, r)
      = if r = (u, (1, 0)) then ph4 (degree A u) * (if X = nbr A u then 1 else 0) else 0 := by
  rw [hadG_apply]
  have : ∀ Y, had n X Y * w1 u A (Y, r)
      = if r = (u, (1, 0)) then ph4 (degree A u) * (had n X Y * had n Y (nbr A u)) else 0 := by
    intro Y
    unfold w1
    rw [w1_eq u A hA]
    split_ifs <;> ring
  simp_rw [this]
  by_cases h : r = (u, ((1 : Fin 4), (0 : ZMod (n + 1))))
  · simp only [h, if_true]
    rw [← mul_sum, had_mul_had]
  · simp [h]

theorem addP_hadG_w1 (hA : IsSimple A) (X : Fin n → Bool) (r : Rg n) :
    ((permG (addP n) : Matrix (Sg n) (Sg n) ℂ).mulVec
      ((hadG n : Matrix (Sg n) (Sg n) ℂ).mulVec (w1 u A))) (X, r)
      = if (r.1, (r.2.1, r.2.2 - popC X)) = (u, (1, 0)) then
          ph4 (degree A u) * (if X = nbr A u then 1 else 0) else 0 := by
  rw [permG_apply]
  have : addP n (X, r) = (X, (r.1, (r.2.1, r.2.2 - popC X))) := rfl
  rw [this, hadG_w1 u A hA]

theorem degAlg_state2 (hA : IsSimple A) :
    (degAlg u).state 4 A 2 (by norm_num) = fun s =>
      if s.2 = (u, (2, popC (nbr A u))) then ph4 (degree A u) * had n s.1 (nbr A u) else 0 := by
  funext ⟨X, u', p, D⟩
  change (((degAlg u).U ⟨2, by norm_num⟩ : Matrix.unitaryGroup (Sg n) ℂ) : Matrix (Sg n) (Sg n) ℂ).mulVec
    (w1 u A) (X, u', p, D) = _
  have hU : (((degAlg u).U ⟨2, by norm_num⟩ : Matrix.unitaryGroup (Sg n) ℂ) : Matrix (Sg n) (Sg n) ℂ)
      = (permG (shiftP n) : Matrix (Sg n) (Sg n) ℂ) * (hadG n : Matrix (Sg n) (Sg n) ℂ)
        * (permG (addP n) : Matrix (Sg n) (Sg n) ℂ) * (hadG n : Matrix (Sg n) (Sg n) ℂ) := rfl
  rw [hU]
  simp only [← Matrix.mulVec_mulVec]
  rw [permG_apply, shiftP_apply, hadG_apply]
  simp_rw [addP_hadG_w1 u A hA]
  have hp : (p - 1 = 1) ↔ (p = 2) := by
    constructor
    · intro h; have := congrArg (· + 1) h; simpa using this
    · intro h; subst h; decide
  rw [sum_eq_single (nbr A u)]
  · by_cases h : (u', (p, D)) = (u, ((2 : Fin 4), popC (nbr A u)))
    · obtain ⟨rfl, rfl, rfl⟩ : u' = u ∧ p = 2 ∧ D = popC (nbr A u) := by simpa [Prod.ext_iff] using h
      simp
      ring
    · have h2 : ¬ ((u', (p - 1, D - popC (nbr A u))) = (u, ((1 : Fin 4), (0 : ZMod (n + 1))))) := by
        intro h'
        apply h
        obtain ⟨h1, h3⟩ := Prod.mk.inj h'
        obtain ⟨h4, h5⟩ := Prod.mk.inj h3
        exact Prod.ext h1 (Prod.ext (hp.mp h4) (sub_eq_zero.mp h5))
      simp only [h2, h, if_false, mul_zero]
  · intro Y _ hY
    simp [hY]
  · simp

theorem ph4_neg_mul (t : ℤ) : ph4 (-t) * ph4 t = 1 := by
  unfold ph4
  rw [← AddChar.map_add_eq_mul]
  simp

theorem degAlg_phase_two (X : Fin n → Bool) (u' : Fin n) (D : ZMod (n + 1)) :
    (degAlg u).phase 4 A (X, u', 2, D) = ph4 (-cut A (Function.update X u' true)) := by
  rw [degAlg_phase]
  have : ((if ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 3) then (1 : ℤ) else -1)) = -1 := by decide
  have h2 : decide ((2 : Fin 4) = 0 ∨ (2 : Fin 4) = 2) = true := by decide
  rw [this, h2]
  congr 1
  ring

theorem degAlg_phase_three (X : Fin n → Bool) (u' : Fin n) (D : ZMod (n + 1)) :
    (degAlg u).phase 4 A (X, u', 3, D) = ph4 (cut A (Function.update X u' false)) := by
  rw [degAlg_phase]
  have : ((if ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 3) then (1 : ℤ) else -1)) = 1 := by decide
  have h2 : decide ((3 : Fin 4) = 0 ∨ (3 : Fin 4) = 2) = false := by decide
  rw [this, h2]
  congr 1
  ring

theorem degAlg_state3 (hA : IsSimple A) :
    (degAlg u).state 4 A 3 (by norm_num) = fun s =>
      if s.2 = (u, (3, popC (nbr A u))) then
        ph4 (degree A u) * had n s.1 (nbr A u) * ph4 (-cut A (Function.update s.1 u true)) else 0 := by
  funext ⟨X, u', p, D⟩
  change ((permG (shiftP n) : Matrix (Sg n) (Sg n) ℂ).mulVec
    fun s => (degAlg u).phase 4 A s * (degAlg u).state 4 A 2 (by norm_num) s) (X, u', p, D) = _
  rw [permG_apply, shiftP_apply, degAlg_state2 u A hA]
  have hp : (p - 1 = 2) ↔ (p = 3) := by
    constructor
    · intro h; have := congrArg (· + 1) h; simpa using this
    · intro h; subst h; decide
  by_cases h : (u', (p, D)) = (u, ((3 : Fin 4), popC (nbr A u)))
  · obtain ⟨h1, h2, h3⟩ : u' = u ∧ p = 3 ∧ D = popC (nbr A u) := by simpa [Prod.ext_iff] using h
    subst h1 h2 h3
    have e : ((3 : Fin 4) - 1) = 2 := by decide
    simp only [e, degAlg_phase_two]
    simp
    ring
  · have h2 : ¬ ((u', (p - 1, D)) = (u, ((2 : Fin 4), popC (nbr A u)))) := by
      intro h'
      apply h
      obtain ⟨h1, h3⟩ := Prod.mk.inj h'
      obtain ⟨h4, h5⟩ := Prod.mk.inj h3
      exact Prod.ext h1 (Prod.ext (hp.mp h4) h5)
    dsimp only
    rw [if_neg h2, if_neg h, mul_zero]

theorem ph4_add (x y : ℤ) : ph4 (x + y) = ph4 x * ph4 y := by
  unfold ph4
  push_cast
  exact AddChar.map_add_eq_mul _ _ _

theorem w3_eq (hA : IsSimple A) (Y : Fin n → Bool) (r : Rg n) :
    (degAlg u).phase 4 A (Y, r) * (degAlg u).state 4 A 3 (by norm_num) (Y, r)
      = if r = (u, (3, popC (nbr A u))) then kappa n 2 else 0 := by
  rw [degAlg_state3 u A hA]
  obtain ⟨u', p, D⟩ := r
  by_cases h : (u', (p, D)) = (u, ((3 : Fin 4), popC (nbr A u)))
  · obtain ⟨h1, h2, h3⟩ : u' = u ∧ p = 3 ∧ D = popC (nbr A u) := by simpa [Prod.ext_iff] using h
    subst h1 h2 h3
    simp only [if_true]
    rw [degAlg_phase_three]
    have hd := phase_diff hA u' Y
    have e1 : ph4 (cut A (Function.update Y u' false)) * ph4 (-cut A (Function.update Y u' true))
        = ph4 (-(cut A (Function.update Y u' true) - cut A (Function.update Y u' false))) := by
      rw [← ph4_add]
      congr 1
      ring
    have e2 := ph4_neg_mul (cut A (Function.update Y u' true) - cut A (Function.update Y u' false))
    rw [hd] at e2
    simp only [had, Matrix.of_apply] 
    simp_rw [Bool.and_comm (Y _)]
    calc ph4 (cut A (Function.update Y u' false)) *
          (ph4 (degree A u') * (kappa n 2 * ∏ j, sgn (nbr A u' j && Y j)) *
            ph4 (-cut A (Function.update Y u' true)))
        = kappa n 2 * (ph4 (cut A (Function.update Y u' false)) * ph4 (-cut A (Function.update Y u' true)))
            * (ph4 (degree A u') * ∏ j, sgn (nbr A u' j && Y j)) := by ring
      _ = kappa n 2 := by
        rw [e1, mul_assoc, e2, mul_one]
  · simp [h]

theorem had_zero (Y : Fin n → Bool) : had n Y (fun _ => false) = kappa n 2 := by
  simp [had, sgn]

theorem degAlg_state4 (hA : IsSimple A) :
    (degAlg u).state 4 A 4 le_rfl = fun s =>
      if s = (fun _ => false, (u, (3, popC (nbr A u)))) then 1 else 0 := by
  funext ⟨X, r⟩
  change ((hadG n : Matrix (Sg n) (Sg n) ℂ).mulVec
    fun s => (degAlg u).phase 4 A s * (degAlg u).state 4 A 3 (by norm_num) s) (X, r) = _
  rw [hadG_apply]
  have : ∀ Y, had n X Y * ((degAlg u).phase 4 A (Y, r) * (degAlg u).state 4 A 3 (by norm_num) (Y, r))
      = if r = (u, (3, popC (nbr A u))) then had n X Y * had n Y (fun _ => false) else 0 := by
    intro Y
    rw [w3_eq u A hA, had_zero]
    split_ifs <;> simp
  simp_rw [this]
  by_cases h : r = (u, ((3 : Fin 4), popC (nbr A u)))
  · simp only [h, if_true]
    rw [had_mul_had]
    by_cases hX : X = fun _ => false
    · simp [hX]
    · have : ¬ ((X, (u, ((3 : Fin 4), popC (nbr A u)))) = ((fun _ => false : Fin n → Bool), (u, ((3 : Fin 4), popC (nbr A u))))) :=
        fun h' => hX (congrArg Prod.fst h')
      simp [hX, this]
  · have : ¬ ((X, r) = ((fun _ => false : Fin n → Bool), (u, ((3 : Fin 4), popC (nbr A u))))) :=
      fun h' => h (congrArg Prod.snd h')
    simp [h, this]

theorem popC_val (hA : IsSimple A) (u : Fin n) : ((popC (nbr A u)).val : ℤ) = degree A u := by
  have hlt : (univ.filter fun j => nbr A u j = true).card < n + 1 :=
    Nat.lt_succ_of_le ((card_le_univ _).trans (by simp))
  rw [degree_eq_card hA u]
  unfold popC
  rw [ZMod.val_natCast_of_lt hlt]

/-- **Four cut queries modulo 4 compute the degree exactly.** On every simple graph the algorithm `degAlg u`
ends in the basis state `|0, u, 3, deg u⟩`, so its output equals `deg u` with certainty. -/
theorem degAlg_errAt (hA : IsSimple A) : (degAlg u).errAt 4 A (degree A u) = 0 := by
  unfold QAlg.errAt
  refine sum_eq_zero fun s _ => ?_
  rw [degAlg_state4 u A hA]
  by_cases h : s = ((fun _ => false : Fin n → Bool), (u, ((3 : Fin 4), popC (nbr A u))))
  · subst h
    have : (degAlg u).out ((fun _ => false : Fin n → Bool), (u, ((3 : Fin 4), popC (nbr A u)))) = degree A u :=
      popC_val A hA u
    simp [this]
  · simp [h]

/-- The output law of the circuit: the degree with probability `1`. -/
theorem degAlg_acc (hA : IsSimple A) (d : ℤ) : (degAlg u).acc 4 A d = if d = degree A u then 1 else 0 := by
  unfold QAlg.acc
  rw [sum_eq_single ((fun _ => false : Fin n → Bool), (u, ((3 : Fin 4), popC (nbr A u))))]
  · have : (degAlg u).out ((fun _ => false : Fin n → Bool), (u, ((3 : Fin 4), popC (nbr A u)))) = degree A u :=
      popC_val A hA u
    rw [degAlg_state4 u A hA]
    simp only [this, if_true, Complex.normSq_one]
    by_cases h : d = degree A u
    · simp [h]
    · simp [h, Ne.symm h]
  · intro s _ hs
    rw [degAlg_state4 u A hA]
    simp [hs]
  · simp

end Circuit

end CutQuery
