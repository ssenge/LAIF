import Mathlib
import LegendreRecon
import LegF

/-!
# Theorem 1 as a circuit: gates, unitarity and the output distribution

Model. A state on a finite index type `α` is a vector `α → ℂ`; its squared norm is `nrm`. A gate is an
explicit linear map. The registers are: the field register `F`, the rank register `Fin d`, and flag
qubits (`Bool`) that record the discarded branches (oracle value zero, Fourier index zero).

The gates of Theorem 1 are

* `oracleFlagGate`   : `|x⟩ ↦ χ(f x)|x⟩|0⟩` if `f x ≠ 0`, `|x⟩ ↦ |x⟩|1⟩` if `f x = 0` (query and phase),
* `permGate`         : `|x, b⟩ ↦ |h x, r x, b⟩` (the coherent map `x ↦ (y, j)`),
* `fourierGate ψ a`  : `|y⟩ ↦ q^{-1/2} Σ_k ψ(a k y)|k⟩` (`a = 1` Fourier, `a = -1` inverse transform),
* `chiFlagGate χ`    : `|k⟩ ↦ χ(k)|k⟩|0⟩` for `k ≠ 0`, `|0⟩ ↦ |0⟩|1⟩`.

The cited primitive is the coherent root finding: the hypothesis `RankLabelling h r` states only that
`r` numbers the roots of `h X - y` by `0, ..., m(y) - 1` for every `y`, i.e. that `x ↦ (h x, r x)` is an
injective (reversible) map.
-/

open Finset Polynomial

namespace LegCirc

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### States and gates -/

/-- Squared norm of a state. -/
noncomputable def nrm {α : Type*} [Fintype α] (v : α → ℂ) : ℝ := ∑ a, Complex.normSq (v a)

/-- The amplitude `q^{-1/2}`. -/
noncomputable def isq (F : Type*) [Fintype F] : ℂ := (((Fintype.card F : ℝ).sqrt : ℝ) : ℂ)⁻¹

/-- The uniform state `q^{-1/2} Σ_x |x⟩`. -/
noncomputable def unif (F : Type*) [Fintype F] : F → ℂ := fun _ => isq F

/-- Query and phase gate with flag: the flag is `1` exactly on the points with `f x = 0`. -/
noncomputable def oracleFlagGate (χ : MulChar F ℂ) (f : F → F) (v : F → ℂ) : F × Bool → ℂ :=
  fun p => if p.2 then (if f p.1 = 0 then v p.1 else 0) else χ (f p.1) * v p.1

/-- The coherent map `x ↦ (h x, r x)` on the field register, with a flag spectator. -/
noncomputable def permGate {d : ℕ} (h : F → F) (r : F → Fin d) (v : F × Bool → ℂ) :
    F × (Fin d × Bool) → ℂ :=
  fun p => ∑ x ∈ univ.filter (fun x => h x = p.1 ∧ r x = p.2.1), v (x, p.2.2)

/-- The finite Fourier gate on the field register with spectator register `S`:
`|y⟩ ↦ q^{-1/2} Σ_k ψ(a k y) |k⟩`. -/
noncomputable def fourierGate {S : Type*} (ψ : AddChar F ℂ) (a : F) (v : F × S → ℂ) : F × S → ℂ :=
  fun p => isq F * ∑ y, ψ (a * p.1 * y) * v (y, p.2)

/-- Multiplication by `χ(k)` with flag. -/
noncomputable def chiFlagGate {S : Type*} (χ : MulChar F ℂ) (v : F × S → ℂ) : F × (S × Bool) → ℂ :=
  fun p => if p.2.2 then (if p.1 = 0 then v (p.1, p.2.1) else 0) else χ p.1 * v (p.1, p.2.1)

/-! ### Unitarity (norm preservation) of each gate -/

theorem normSq_isq : Complex.normSq (isq F) = 1 / (Fintype.card F : ℝ) := by
  unfold isq
  rw [Complex.normSq_inv, Complex.normSq_ofReal, one_div]
  congr 1
  rw [← sq, Real.sq_sqrt (by positivity)]

theorem nrm_unif : nrm (unif F) = 1 := by
  unfold nrm unif
  simp only [normSq_isq, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The oracle gate is an isometry. -/
theorem oracleFlagGate_nrm (χ : MulChar F ℂ) (f : F → F) (v : F → ℂ) :
    nrm (oracleFlagGate χ f v) = nrm v := by
  classical
  unfold nrm
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_bool]
  simp only [oracleFlagGate, if_true, if_false]
  by_cases hx : f x = 0
  · simp [hx, MulChar.map_zero]
  · simp [hx, Complex.normSq_mul, LegendreRecon.normSq_char χ hx]

/-- The probability that the oracle value is nonzero (flag `0`): `N/q`. -/
theorem oracle_keep_prob (χ : MulChar F ℂ) (f : F → F) :
    ∑ x, Complex.normSq (oracleFlagGate χ f (unif F) (x, false)) =
      ((univ.filter fun x => f x ≠ 0).card : ℝ) / Fintype.card F := by
  classical
  rw [Finset.card_filter, Nat.cast_sum, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : f x = 0
  · simp [oracleFlagGate, hx, MulChar.map_zero]
  · simp [oracleFlagGate, unif, hx, Complex.normSq_mul, LegendreRecon.normSq_char χ hx, normSq_isq]

/-- The multiplication gate with flag is an isometry. -/
theorem chiFlagGate_nrm {S : Type*} [Fintype S] (χ : MulChar F ℂ) (v : F × S → ℂ) :
    nrm (chiFlagGate χ v) = nrm v := by
  classical
  unfold nrm
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Fintype.sum_bool]
  simp only [chiFlagGate, if_true, if_false]
  by_cases hk : k = 0
  · simp [hk, MulChar.map_zero]
  · simp [hk, Complex.normSq_mul, LegendreRecon.normSq_char χ hk]

/-- Orthogonality of the rows of the Fourier matrix. -/
theorem fourier_orth (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (a : F) (ha : a ≠ 0) (y y' : F) :
    ∑ k, ψ (a * k * y) * (starRingEnd ℂ) (ψ (a * k * y')) = if y = y' then (Fintype.card F : ℂ) else 0 := by
  have e : ∀ k, ψ (a * k * y) * (starRingEnd ℂ) (ψ (a * k * y')) = ψ (k * (a * (y - y'))) := by
    intro k
    rw [← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
    congr 1
    ring
  simp_rw [e]
  rw [AddChar.sum_mulShift _ hψ]
  have : a * (y - y') = 0 ↔ y = y' := by
    rw [mul_eq_zero, sub_eq_zero]; simp [ha]
  simp [this]

theorem fourier_slice (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (a : F) (ha : a ≠ 0) (w : F → ℂ) :
    ∑ k, Complex.normSq (isq F * ∑ y, ψ (a * k * y) * w y) = ∑ y, Complex.normSq (w y) := by
  have hq : (Fintype.card F : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.normSq_mul, normSq_isq, Complex.ofReal_mul,
    Complex.normSq_eq_conj_mul_self (z := ∑ y, ψ (a * _ * y) * w y)]
  simp only [Complex.normSq_eq_conj_mul_self (z := w _)]
  have key : ∑ k, (starRingEnd ℂ) (∑ y, ψ (a * k * y) * w y) * ∑ y, ψ (a * k * y) * w y =
      ∑ y, ∑ y', (starRingEnd ℂ) (w y) * w y' * ∑ k, ψ (a * k * y') * (starRingEnd ℂ) (ψ (a * k * y)) := by
    simp only [map_sum, map_mul, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm, Finset.sum_congr rfl (fun y' _ => Finset.sum_comm), Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    refine Finset.sum_congr rfl fun y' _ => ?_
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [← Finset.mul_sum, key]
  simp_rw [fourier_orth ψ hψ a ha]
  simp only [mul_ite, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  push_cast
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  field_simp

/-- The Fourier gate is an isometry (Parseval), for every `a ≠ 0` and primitive `ψ`. -/
theorem fourierGate_nrm {S : Type*} [Fintype S] (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (a : F)
    (ha : a ≠ 0) (v : F × S → ℂ) : nrm (fourierGate ψ a v) = nrm v := by
  unfold nrm
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact fourier_slice ψ hψ a ha (fun y => v (y, s))

/-- Fibres of an injective map have at most one point, so squared norms add. -/
theorem perm_slice {β : Type*} [Fintype β] [DecidableEq β] (π : F → β) (hπ : Function.Injective π)
    (w : F → ℂ) :
    ∑ p, Complex.normSq (∑ x ∈ univ.filter (fun x => π x = p), w x) = ∑ x, Complex.normSq (w x) := by
  have e : ∀ p, Complex.normSq (∑ x ∈ univ.filter (fun x => π x = p), w x) =
      ∑ x ∈ univ.filter (fun x => π x = p), Complex.normSq (w x) := by
    intro p
    by_cases hp : ∃ x0, π x0 = p
    · obtain ⟨x0, h0⟩ := hp
      have : univ.filter (fun x => π x = p) = {x0} := by
        ext x
        simp only [mem_filter, mem_univ, true_and, mem_singleton]
        exact ⟨fun h => hπ (h.trans h0.symm), fun h => h ▸ h0⟩
      rw [this]; simp
    · have : univ.filter (fun x => π x = p) = ∅ := by
        ext x
        simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
        exact fun h => hp ⟨x, h⟩
      rw [this]; simp
  simp_rw [e]
  exact Finset.sum_fiberwise univ π (fun x => Complex.normSq (w x))

/-- The coherent map `x ↦ (h x, r x)` is an isometry when it is injective. -/
theorem permGate_nrm {d : ℕ} (h : F → F) (r : F → Fin d) (hinj : Function.Injective (fun x => (h x, r x)))
    (v : F × Bool → ℂ) : nrm (permGate h r v) = nrm v := by
  unfold nrm permGate
  have reorder : ∀ g : F × (Fin d × Bool) → ℝ,
      ∑ p, g p = ∑ b : Bool, ∑ q : F × Fin d, g (q.1, (q.2, b)) := by
    intro g
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_congr rfl (fun y _ => Finset.sum_comm), Finset.sum_comm]
  rw [reorder, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun b _ => ?_
  have := perm_slice (fun x => (h x, r x)) hinj (fun x => v (x, b))
  simp only [Prod.ext_iff] at this
  exact this

/-! ### The cited primitive: coherent root finding as a reversible gate -/

/-- Coherent randomized root finding (cited primitive, poly(d, log q) time, Section 1 step 2 of the
written proof): the rank labelling `r` numbers the roots of `h X - y` by `0, ..., m(y) - 1` for every
`y`. It states only that `x ↦ (h x, r x)` is a bijection of `F` onto the pairs `(y, j)`, `j < m(y)`. -/
def RankLabelling {d : ℕ} (h : F[X]) (r : F → Fin d) : Prop :=
  ∀ y : F, Set.BijOn (fun x => (r x : ℕ)) {x | h.eval x = y} (Set.Iio (LegF.fibre h y).card)

/-- A rank labelling makes the coherent map injective, hence a reversible gate. -/
theorem RankLabelling.inj {d : ℕ} {h : F[X]} {r : F → Fin d} (hr : RankLabelling h r) :
    Function.Injective (fun x => (h.eval x, r x)) := by
  intro x1 x2 e
  simp only [Prod.ext_iff] at e
  exact (hr (h.eval x1)).injOn (by simp) (by simp [e.1]) (by simpa [Fin.val_inj] using e.2)

/-- The primitive is satisfiable: a rank labelling exists whenever `d ≥ 1` (the fibres have at most `d`
points). -/
theorem exists_rankLabelling (h : F[X]) (hd : 1 ≤ h.natDegree) :
    ∃ r : F → Fin h.natDegree, RankLabelling h r := by
  classical
  have e : ∀ y, ∃ g : F → ℕ, Set.BijOn g {x | h.eval x = y} (Set.Iio (LegF.fibre h y).card) := by
    intro y
    let eq := (LegF.fibre h y).equivFin
    refine ⟨fun x => if hx : x ∈ LegF.fibre h y then (eq ⟨x, hx⟩ : ℕ) else 0, ?_⟩
    have hmem : ∀ x, h.eval x = y → x ∈ LegF.fibre h y := by
      intro x hx; simp [LegF.fibre, hx]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [Set.mem_setOf_eq] at hx
      simp only [Set.mem_Iio, dif_pos (hmem x hx)]
      exact (eq ⟨x, hmem x hx⟩).isLt
    · intro x1 hx1 x2 hx2 e
      simp only [Set.mem_setOf_eq] at hx1 hx2
      simp only [dif_pos (hmem x1 hx1), dif_pos (hmem x2 hx2), Fin.val_inj] at e
      exact congrArg Subtype.val (eq.injective e)
    · intro j hj
      refine ⟨(eq.symm ⟨j, hj⟩ : LegF.fibre h y), ?_, ?_⟩
      · have := (eq.symm ⟨j, hj⟩).2
        simp only [LegF.fibre, mem_filter, mem_univ, true_and] at this
        exact this
      · simp only [dif_pos (eq.symm ⟨j, hj⟩).2]
        simp
  choose g hg using e
  refine ⟨fun x => ⟨g (h.eval x) x % h.natDegree, Nat.mod_lt _ hd⟩, fun y => ?_⟩
  refine (hg y).congr fun x hx => ?_
  simp only [Set.mem_setOf_eq] at hx
  simp only [hx]
  have := (hg y).mapsTo hx
  have h2 := LegF.fibre_card_le h hd y
  simp only [Set.mem_Iio] at this
  exact (Nat.mod_eq_of_lt (lt_of_lt_of_le this h2)).symm

/-! ### The circuit of Theorem 1, step by step -/

/-- State after the query: `Σ_x χ(f x) q^{-1/2} |x⟩|0⟩ + (discarded branch)|·⟩|1⟩`, `f x = h x - D`. -/
noncomputable def stateQuery (χ : MulChar F ℂ) (h : F[X]) (D : F) : F × Bool → ℂ :=
  oracleFlagGate χ (fun x => h.eval x - D) (unif F)

/-- State after the coherent map `x ↦ (h x, r x)`. -/
noncomputable def stateRank {d : ℕ} (χ : MulChar F ℂ) (h : F[X]) (r : F → Fin d) (D : F) :
    F × (Fin d × Bool) → ℂ :=
  permGate (fun x => h.eval x) r (stateQuery χ h D)

/-- The state just before the final measurement: Fourier transform, multiplication by `χ`, inverse
Fourier transform. -/
noncomputable def stateFinal {d : ℕ} (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (h : F[X]) (r : F → Fin d)
    (D : F) : F × ((Fin d × Bool) × Bool) → ℂ :=
  fourierGate ψ (-1) (chiFlagGate χ (fourierGate ψ 1 (stateRank χ h r D)))

/-- After the rank measurement `j` the state is `q^{-1/2} Σ_{y ∈ H_j} χ(y - D) |y⟩`. -/
theorem stateRank_apply {d : ℕ} (χ : MulChar F ℂ) (h : F[X]) (r : F → Fin d) (hr : RankLabelling h r)
    (D : F) (y : F) (j : Fin d) :
    stateRank χ h r D (y, (j, false)) =
      if y ∈ LegF.rankSet h j then isq F * χ (y - D) else 0 := by
  classical
  unfold stateRank permGate stateQuery oracleFlagGate unif
  simp only [Bool.false_eq_true, if_false]
  by_cases hj : (j : ℕ) < (LegF.fibre h y).card
  · obtain ⟨x0, hx0, hrx0⟩ := (hr y).surjOn (show (j : ℕ) ∈ Set.Iio (LegF.fibre h y).card from hj)
    have hx0' : h.eval x0 = y := hx0
    have : univ.filter (fun x => h.eval x = y ∧ r x = j) = {x0} := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩
        exact (hr y).injOn (show h.eval x = y from h1) hx0 (by rw [h2]; exact hrx0.symm)
      · rintro rfl
        exact ⟨hx0', Fin.ext hrx0⟩
    rw [this, sum_singleton, if_pos (LegF.mem_rankSet.mpr hj), hx0']
    ring
  · have : univ.filter (fun x => h.eval x = y ∧ r x = j) = ∅ := by
      ext x
      simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
      rintro ⟨h1, h2⟩
      apply hj
      have := (hr y).mapsTo (show h.eval x = y from h1)
      simpa [h2] using this
    rw [this, sum_empty, if_neg (fun hm => hj (LegF.mem_rankSet.mp hm))]

/-- **The amplitude identity through the gates.** The amplitude of the outcome `D` (in rank slice `j`,
both flags `0`) of the state before the final measurement equals `q^{-3/2} g(χ, ψ) |H_j \ {D}|`; the
double sum is the one of `LegendreRecon.amplitude`. -/
theorem stateFinal_apply {d : ℕ} (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (h : F[X])
    (r : F → Fin d) (hr : RankLabelling h r) (D : F) (j : Fin d) :
    stateFinal χ ψ h r D (D, ((j, false), false)) =
      isq F * (isq F * (isq F * ∑ k, χ k * ψ (-(k * D)) *
        ∑ y, (if y ∈ LegF.rankSet h j then (1 : ℂ) else 0) * χ (y - D) * ψ (k * y))) := by
  unfold stateFinal fourierGate chiFlagGate
  simp only [Bool.false_eq_true, if_false]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have e : ∑ y, ψ (1 * k * y) * stateRank χ h r D (y, j, false) =
      isq F * ∑ y, (if y ∈ LegF.rankSet h j then (1 : ℂ) else 0) * χ (y - D) * ψ (k * y) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [stateRank_apply χ h r hr D y j]
    split_ifs <;> simp [one_mul] <;> ring
  rw [e, show (-1 : F) * D * k = -(k * D) by ring]
  ring

/-- The final amplitude in closed form: `q^{-3/2} g(χ, ψ) |H_j \ {D}|`. -/
theorem stateFinal_eq {d : ℕ} (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (h : F[X])
    (r : F → Fin d) (hr : RankLabelling h r) (D : F) (j : Fin d) :
    stateFinal χ ψ h r D (D, ((j, false), false)) =
      isq F * (isq F * (isq F * (gaussSum χ ψ * ((LegF.rankDiff h D j).card : ℂ)))) := by
  rw [stateFinal_apply χ hχ ψ h r hr D j, LegendreRecon.amplitude χ hχ ψ]
  congr 4
  rw [Finset.sum_ite_mem, Finset.card_eq_sum_ones, Nat.cast_sum]
  simp only [Nat.cast_one]
  congr 1
  ext y
  simp [LegF.rankDiff, and_comm]

/-- **The measurement distribution of the circuit.** The probability of the outcome `(D, j)` equals
`P(j) P(D | j) = rankProb * rankSuccess` of `LegF`. -/
theorem circuit_prob (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F)
    (r : F → Fin h.natDegree) (hr : RankLabelling h r) (D : F) (j : Fin h.natDegree) :
    Complex.normSq (stateFinal χ ψ h r D (D, ((j, false), false))) =
      LegF.rankProb h D j * LegF.rankSuccess χ ψ h D j := by
  rw [LegF.term_eq χ hχ ψ hψ h hd hq D j, stateFinal_eq χ hχ ψ h r hr D j]
  simp only [Complex.normSq_mul, normSq_isq, LegendreRecon.normSq_gaussSum χ hχ ψ hψ,
    Complex.normSq_natCast]
  have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp

/-- The total probability of the outcome `D` (summed over the measured ranks) is `LegF.successProb`. -/
theorem circuit_success (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F)
    (r : F → Fin h.natDegree) (hr : RankLabelling h r) (D : F) :
    ∑ j : Fin h.natDegree, Complex.normSq (stateFinal χ ψ h r D (D, ((j, false), false))) =
      LegF.successProb χ ψ h D := by
  unfold LegF.successProb
  rw [← Fin.sum_univ_eq_sum_range (fun j => LegF.rankProb h D j * LegF.rankSuccess χ ψ h D j)]
  exact Finset.sum_congr rfl fun j _ => circuit_prob χ hχ ψ hψ h hd hq r hr D j

/-- Probability that the oracle value is nonzero (the run is kept): `N/q`. -/
theorem keep_prob (χ : MulChar F ℂ) (h : F[X]) (D : F) :
    ∑ x, Complex.normSq (stateQuery χ h D (x, false)) =
      (LegF.nonzeroCount h D : ℝ) / Fintype.card F := by
  unfold stateQuery
  rw [oracle_keep_prob χ (fun x => h.eval x - D)]
  congr 3
  ext x
  simp

/-- The probability of measuring the rank `j` (flag `0`) is `LegF.rankProb`. -/
theorem rank_prob {d : ℕ} (χ : MulChar F ℂ) (h : F[X]) (hd : 1 ≤ h.natDegree)
    (hq : h.natDegree < Fintype.card F) (r : F → Fin d) (hr : RankLabelling h r) (D : F) (j : Fin d) :
    ∑ y, Complex.normSq (stateRank χ h r D (y, (j, false))) = LegF.rankProb h D j := by
  have hq0 : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  have hN : 0 < LegF.nonzeroCount h D := by
    have := LegF.nonzeroCount_ge h hd D
    omega
  have hN0 : (LegF.nonzeroCount h D : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have e : ∀ y, Complex.normSq (stateRank χ h r D (y, (j, false))) =
      Complex.normSq ((if y ∈ LegF.rankSet h j then (1 : ℂ) else 0) * χ (y - D)) / Fintype.card F := by
    intro y
    rw [stateRank_apply χ h r hr D y j]
    split_ifs
    · simp [Complex.normSq_mul, normSq_isq]
      ring
    · simp
  simp_rw [e]
  rw [← Finset.sum_div, LegendreRecon.normSq_state χ (LegF.rankSet h j) D]
  unfold LegF.rankProb
  field_simp
  rfl

/-- **The whole circuit is norm preserving**: the state before the final measurement (all branches,
including the discarded flags) has squared norm `1`. -/
theorem stateFinal_nrm {d : ℕ} (χ : MulChar F ℂ) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive) (h : F[X])
    (r : F → Fin d) (hr : RankLabelling h r) : nrm (stateFinal χ ψ h r D) = 1 := by
  unfold stateFinal
  rw [fourierGate_nrm ψ hψ (-1) (neg_ne_zero.mpr one_ne_zero), chiFlagGate_nrm,
    fourierGate_nrm ψ hψ 1 one_ne_zero]
  unfold stateRank stateQuery
  rw [permGate_nrm _ r hr.inj, oracleFlagGate_nrm, nrm_unif]

/-- **Theorem 1 as a circuit.** Under the root-finding primitive `RankLabelling`, the circuit
(uniform state, query, coherent map, Fourier transform, multiplication by `χ`, inverse Fourier transform)
outputs `D` with the probability `LegF.successProb`, summed over the measured ranks, hence at least
`(1 - d/q)² / d`. -/
theorem circuit_theorem1 (χ : MulChar F ℂ) (hχ : χ ≠ 1) (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (h : F[X]) (hd : 1 ≤ h.natDegree) (hq : h.natDegree < Fintype.card F)
    (r : F → Fin h.natDegree) (hr : RankLabelling h r) (D : F) :
    (1 - (h.natDegree : ℝ) / Fintype.card F) ^ 2 / h.natDegree ≤
      ∑ j : Fin h.natDegree, Complex.normSq (stateFinal χ ψ h r D (D, ((j, false), false))) := by
  rw [circuit_success χ hχ ψ hψ h hd hq r hr D]
  exact LegF.theorem1 χ hχ ψ hψ h hd hq D

/-! ### Non-vacuity and failure without the primitive -/

section Content

open LegF in
/-- The hypotheses hold together over `ZMod 5` (`h = X²`, `D = 0`): a rank labelling exists, the whole
circuit is norm preserving, and the output probability is exactly `8/25 ≥ 9/50`. -/
theorem circuit_content :
    ∃ (χ : MulChar (ZMod 5) ℂ) (ψ : AddChar (ZMod 5) ℂ) (h : (ZMod 5)[X])
      (r : ZMod 5 → Fin h.natDegree),
      χ ≠ 1 ∧ ψ.IsPrimitive ∧ 1 ≤ h.natDegree ∧ h.natDegree < Fintype.card (ZMod 5) ∧
      RankLabelling h r ∧ nrm (stateFinal χ ψ h r 0) = 1 ∧
      ∑ j : Fin h.natDegree, Complex.normSq (stateFinal χ ψ h r 0 (0, ((j, false), false))) = 8 / 25 := by
  have hdeg : (X ^ 2 : (ZMod 5)[X]).natDegree = 2 := natDegree_X_pow 2
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 5
  have hq : (X ^ 2 : (ZMod 5)[X]).natDegree < Fintype.card (ZMod 5) := by
    rw [hdeg, ZMod.card]; norm_num
  have h1 : 1 ≤ (X ^ 2 : (ZMod 5)[X]).natDegree := by rw [hdeg]; norm_num
  obtain ⟨r, hr⟩ := exists_rankLabelling (X ^ 2 : (ZMod 5)[X]) h1
  refine ⟨chi5, ZMod.stdAddChar, X ^ 2, r, chi5_ne_one, hψ, h1, hq, hr,
    stateFinal_nrm _ _ hψ _ r hr, ?_⟩
  rw [circuit_success chi5 chi5_ne_one _ hψ _ h1 hq r hr, success_exact chi5 chi5_ne_one _ hψ _ h1 hq, hdeg]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, rankDiff_X_sq_zero, rankDiff_X_sq_one, ZMod.card]
  norm_num

open LegF in
/-- **Without the primitive the conclusion fails.** If `r` is not a rank labelling (here the constant
`0`, over `ZMod 5` with `h = X²`, which sends the two roots `1, 4` of `h X - 1` to the same index),
the state after the coherent map is not the state `Σ_{y ∈ H_j} χ(y - D)|y⟩` of the written proof: the
amplitude at `(1, 0)` doubles. The gate is then not reversible. -/
theorem stateRank_fails_without_labelling :
    stateRank chi5 (X ^ 2 : (ZMod 5)[X]) (fun _ => (0 : Fin 2)) 0 (1, (0, false)) ≠
      if (1 : ZMod 5) ∈ rankSet (X ^ 2 : (ZMod 5)[X]) ((0 : Fin 2) : ℕ) then isq (ZMod 5) * chi5 (1 - 0) else 0 := by
  have hf : (univ.filter fun x : ZMod 5 => eval x (X ^ 2 : (ZMod 5)[X]) = 1 ∧ True) = {1, 4} := by
    simp only [eval_pow, eval_X, and_true]; decide
  have hmem : (1 : ZMod 5) ∈ rankSet (X ^ 2 : (ZMod 5)[X]) ((0 : Fin 2) : ℕ) := by
    simp only [rankSet, fibre, eval_pow, eval_X]; decide
  have hne : isq (ZMod 5) ≠ 0 := by
    unfold isq
    simp only [ne_eq, inv_eq_zero, Complex.ofReal_eq_zero, Real.sqrt_eq_zero', not_le]
    have : (0 : ℝ) < Fintype.card (ZMod 5) := by exact_mod_cast Fintype.card_pos
    exact this
  unfold stateRank permGate stateQuery oracleFlagGate unif
  simp only [Bool.false_eq_true, if_false]
  rw [hf, if_pos hmem, Finset.sum_pair (by decide)]
  have h4 : eval (4 : ZMod 5) (X ^ 2 : (ZMod 5)[X]) - 0 = 1 := by simp only [eval_pow, eval_X]; decide
  have h1 : eval (1 : ZMod 5) (X ^ 2 : (ZMod 5)[X]) - 0 = 1 := by simp only [eval_pow, eval_X]; decide
  rw [h4, h1, sub_zero, MulChar.map_one]
  intro h
  apply hne
  have : isq (ZMod 5) + isq (ZMod 5) - isq (ZMod 5) = 0 := by
    have h' : isq (ZMod 5) + isq (ZMod 5) = isq (ZMod 5) := by simpa using h
    rw [h']; ring
  simpa using this

end Content

/-! ### Theorem 2: the coset states of the reduction (Section 2, step 3)

Registers: a qubit `b`, the field register `x`, a value register `w`. The state `2^{-1/2} q^{-1/2}
Σ_{b,x} |x⟩|b⟩` is mapped by the (reversible, always injective) encoding gate to
`Σ |x⟩|b⟩|f_b(x)⟩`; the value register is measured and the field register is Fourier transformed.
The hypotheses are the injectivity of `f₀` (cited: Weil bound, Section 2 step 2, enters only as
this hypothesis) and the hidden shift identity `f₁(x) = f₀(x - t)`. -/

/-- The amplitude `2^{-1/2}`. -/
noncomputable def hsq : ℂ := (((2 : ℝ).sqrt : ℝ) : ℂ)⁻¹

theorem normSq_hsq : Complex.normSq hsq = 1 / 2 := by
  unfold hsq
  rw [Complex.normSq_inv, Complex.normSq_ofReal, one_div]
  congr 1
  rw [← sq, Real.sq_sqrt (by norm_num)]

/-- The prepared state `2^{-1/2} q^{-1/2} Σ_{x,b} |x⟩|b⟩`. -/
noncomputable def cosetPrep (F : Type*) [Fintype F] : F × Bool → ℂ := fun _ => hsq * isq F

/-- Encoding gate `|x⟩|b⟩ ↦ |x⟩|b⟩|f_b(x)⟩`. -/
noncomputable def encGate {W : Type*} [DecidableEq W] (f : Bool → F → W) (v : F × Bool → ℂ) :
    F × (Bool × W) → ℂ :=
  fun p => if f p.2.1 p.1 = p.2.2 then v (p.1, p.2.1) else 0

/-- State after encoding and the Fourier transform of the field register, before measuring `(k, w)`. -/
noncomputable def cosetFinal {W : Type*} [DecidableEq W] (ψ : AddChar F ℂ) (f : Bool → F → W) :
    F × (Bool × W) → ℂ :=
  fourierGate ψ 1 (encGate f (cosetPrep F))

theorem nrm_cosetPrep : nrm (cosetPrep F) = 1 := by
  unfold nrm cosetPrep
  simp only [Complex.normSq_mul, normSq_hsq, normSq_isq, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

/-- The encoding gate is an isometry. -/
theorem encGate_nrm {W : Type*} [Fintype W] [DecidableEq W] (f : Bool → F → W) (v : F × Bool → ℂ) :
    nrm (encGate f v) = nrm v := by
  unfold nrm encGate
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have e : ∀ w, Complex.normSq (if f b x = w then v (x, b) else 0) =
      if f b x = w then Complex.normSq (v (x, b)) else 0 := by
    intro w; split_ifs <;> simp
  simp_rw [e]
  simp

/-- The coset circuit is norm preserving. -/
theorem cosetFinal_nrm {W : Type*} [Fintype W] [DecidableEq W] (ψ : AddChar F ℂ) (hψ : ψ.IsPrimitive)
    (f : Bool → F → W) : nrm (cosetFinal ψ f) = 1 := by
  unfold cosetFinal
  rw [fourierGate_nrm ψ hψ 1 one_ne_zero, encGate_nrm, nrm_cosetPrep]

/-- **Coset states with exactly uniform labels.** If `f₀` is injective and `f₁ x = f₀ (x - t)`, then for
`w = f₀ x₀` and every label `k` the amplitude on `b = 1` is `ψ(k t)` times the amplitude on `b = 0`
(the qubit is `|0⟩ + ψ(kt)|1⟩` up to a global phase), and the outcome `(k, w)` has probability
exactly `1/q²`. -/
theorem coset_state {W : Type*} [DecidableEq W] (ψ : AddChar F ℂ) (f : Bool → F → W) (t : F)
    (hinj : Function.Injective (f false)) (hshift : ∀ x, f true x = f false (x - t)) (x0 k : F) :
    cosetFinal ψ f (k, (true, f false x0)) = ψ (k * t) * cosetFinal ψ f (k, (false, f false x0)) ∧
    Complex.normSq (cosetFinal ψ f (k, (false, f false x0))) +
      Complex.normSq (cosetFinal ψ f (k, (true, f false x0))) = 1 / (Fintype.card F : ℝ) ^ 2 := by
  have h0 : cosetFinal ψ f (k, (false, f false x0)) = isq F * (ψ (1 * k * x0) * (hsq * isq F)) := by
    unfold cosetFinal fourierGate encGate cosetPrep
    simp only [Bool.false_eq_true, if_false]
    rw [Finset.sum_eq_single x0]
    · simp
    · intro x _ hx
      rw [if_neg (fun h => hx (hinj h))]; simp
    · simp
  have h1 : cosetFinal ψ f (k, (true, f false x0)) =
      isq F * (ψ (1 * k * (x0 + t)) * (hsq * isq F)) := by
    unfold cosetFinal fourierGate encGate cosetPrep
    simp only [if_true]
    rw [Finset.sum_eq_single (x0 + t)]
    · simp [hshift]
    · intro x _ hx
      rw [hshift, if_neg]; · simp
      intro h
      exact hx (by have := hinj h; rw [sub_eq_iff_eq_add] at this; rw [this])
    · simp
  have hn : ∀ z : F, Complex.normSq (ψ z) = 1 := by
    intro z
    have := ψ.norm_apply z
    rw [Complex.normSq_eq_norm_sq, this]; simp
  refine ⟨?_, ?_⟩
  · rw [h0, h1]; simp only [one_mul]; rw [mul_add, AddChar.map_add_eq_mul]; ring
  · rw [h0, h1]
    simp only [Complex.normSq_mul, hn, normSq_isq, normSq_hsq]
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    field_simp
    ring

/-- Without injectivity of `f₀` the labels are not uniform: for constant `f₀ = f₁` over `ZMod 5` the
amplitude at a nonzero label vanishes, while the uniform value is `1/50`. -/
theorem coset_fails_without_injectivity :
    Complex.normSq (cosetFinal (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) (fun _ _ => (0 : Fin 1))
      (1, (false, 0))) ≠ 1 / (2 * (Fintype.card (ZMod 5) : ℝ) ^ 2) := by
  have hψ : (ZMod.stdAddChar : AddChar (ZMod 5) ℂ).IsPrimitive := ZMod.isPrimitive_stdAddChar 5
  have : cosetFinal (ZMod.stdAddChar : AddChar (ZMod 5) ℂ) (fun _ _ => (0 : Fin 1)) (1, (false, 0)) = 0 := by
    unfold cosetFinal fourierGate encGate cosetPrep
    simp only [Bool.false_eq_true, if_false, ↓reduceIte]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod 5) ℂ)) (1 : ZMod 5) hψ
    simp only [mul_one, one_ne_zero, if_false] at this
    simp [this]
  rw [this]
  simp [ZMod.card]

#print axioms stateFinal_eq
#print axioms circuit_prob
#print axioms circuit_success
#print axioms stateFinal_nrm
#print axioms circuit_theorem1
#print axioms circuit_content
#print axioms stateRank_fails_without_labelling
#print axioms coset_state
#print axioms cosetFinal_nrm
#print axioms coset_fails_without_injectivity

end LegCirc
