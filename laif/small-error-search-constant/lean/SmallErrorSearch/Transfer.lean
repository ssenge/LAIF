import Mathlib

/-!
# Standard-oracle transfer for two projectors

A state on one Jordan block is a `2 × 2` matrix `M(w)`, rows `u, t` and columns the basis of the
extra qubit, whose entries are Laurent polynomials in `w = e^{iθ}`; here `M : L` with
`L = AddMonoidAlgebra Mat ℤ`. With `v = (1, -i)` the projector is
`P(w) = I/2 + (v vᵀ w² + v̄ v̄ᵀ w⁻²)/4` (`Phat`), `|s⟩ = (v w + v̄ w⁻¹)/2`, and `Π = |t⟩⟨t|`.
The operators `F_K = (I - P) ⊗ I + P ⊗ K` and `Q_R = (I - Π) ⊗ I + Π ⊗ R` act as
`M ↦ M + P M (K - I)ᵀ` and `M ↦ M + Π M (R - I)ᵀ`.

* `ev_Phat`, `ev_sOf`, `ev_circ`: evaluation at `w = e^{iθ}` gives `P = |p⟩⟨p|`,
  `p = cos θ u + sin θ t`, and the actual block circuit.
* `Adm`: admissibility (a)-(d), with (a) as `∑_n tr(M_nᴴ M_{n+k}) = [k = 0]`.
* `gram_op`: (a) is invariant under `(I - E) ⊗ I + E ⊗ U` for `E` self-adjoint idempotent and
  `U` unitary.
* `peel`: the lemma; an admissible state of degree `d ≥ 3` is mapped by `Q_R F_K` to an admissible
  state of degree `d - 2`, with `K, R` reflections of the real plane `V = {(p, p̄)}` or identities.
* `peel_all`, `adm_prep`, `block_transfer`: for every phase list, a unit `a₀` and `m` pairs
  `(K_j, R_j)` with `F_{K_1} Q_{R_1} ⋯ F_{K_m} Q_{R_m} (p(θ) ⊗ a₀) = (V₊p ⊗ |0⟩ + V₋p ⊗ |1⟩)/√2`
  for every `θ`, including `θ = 0` and `θ = π/2`.
* `theorem6`: the failure probability of this circuit equals `|⟨u|V₊ p(θ)⟩|²` at every `θ`.
* `theorem7`: the same circuit on any complex vector space with two maps `P, Π` satisfying
  `JordanData`, a consequence of Jordan's lemma taken as a hypothesis, for every `ψ` with `Pψ = ψ`.
* Non-vacuity: `not_adm_zero`, `block_content`, `jordanData_block`.
-/

open Matrix Complex ComplexConjugate

namespace SmallErrorSearch.Transfer

/-- Complex `2 × 2` matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

/-- Laurent polynomials in `w` with `2 × 2` matrix coefficients. -/
abbrev L := AddMonoidAlgebra Mat ℤ

open AddMonoidAlgebra

attribute [-simp] LaurentPolynomial.single_eq_C_mul_T Complex.ofReal_cos Complex.ofReal_sin

noncomputable section

/-! ## Coefficients -/

@[simp] lemma coeff_add_apply (x y : L) (n : ℤ) : (x + y).coeff n = x.coeff n + y.coeff n := rfl

lemma coeff_single' (a : ℤ) (A : Mat) (n : ℤ) :
    (single a A).coeff n = if a = n then A else 0 := by
  simp [coeff_single, Finsupp.single_apply]

lemma coeff_single_mul' (a : ℤ) (A : Mat) (x : L) (n : ℤ) :
    (single a A * x).coeff n = A * x.coeff (n - a) := by
  rw [coeff_single_mul_apply]; congr 2; ring

lemma coeff_mul_single0 (x : L) (B : Mat) (n : ℤ) :
    (x * single 0 B).coeff n = x.coeff n * B := by
  rw [coeff_mul_single_apply]; simp

/-! ## The adjoint `M(w) ↦ M(1/w̄)ᴴ` and the trace -/

/-- The adjoint on the unit circle: coefficient `n` becomes the conjugate transpose of
coefficient `-n`. -/
def adj (M : L) : L := ∑ n ∈ M.coeff.support, single (-n) (M.coeff n)ᴴ

lemma coeff_adj (M : L) (m : ℤ) : (adj M).coeff m = (M.coeff (-m))ᴴ := by
  classical
  unfold adj
  rw [coeff_sum, Finset.sum_apply']
  simp only [coeff_single']
  rw [Finset.sum_eq_single (-m)]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h; apply hb; omega
  · intro h
    simp only [Finsupp.mem_support_iff, not_not] at h
    simp [h]

lemma adj_ext {x y : L} (h : ∀ n, x.coeff n = y.coeff n) : x = y := by
  apply AddMonoidAlgebra.ext; exact Finsupp.ext h

lemma adj_zero : adj 0 = 0 := adj_ext fun n => by simp [coeff_adj]

lemma adj_add (x y : L) : adj (x + y) = adj x + adj y :=
  adj_ext fun n => by simp [coeff_adj, conjTranspose_add]

lemma adj_single (a : ℤ) (A : Mat) : adj (single a A) = single (-a) Aᴴ :=
  adj_ext fun n => by
    simp only [coeff_adj, coeff_single']
    by_cases h : a = -n
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg h, if_neg (by omega), conjTranspose_zero]

lemma adj_mul (x y : L) : adj (x * y) = adj y * adj x := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp [adj_zero]
  | add a b ha hb => rw [add_mul, adj_add, adj_add, ha, hb, mul_add]
  | single a A =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp [adj_zero]
    | add c e hc he => rw [mul_add, adj_add, adj_add, hc, he, add_mul]
    | single b B =>
      rw [single_mul_single, adj_single, adj_single, adj_single, single_mul_single,
        conjTranspose_mul]
      congr 1; ring

/-- The trace of the coefficients is cyclic. -/
lemma tr_comm (x y : L) (k : ℤ) : trace ((x * y).coeff k) = trace ((y * x).coeff k) := by
  induction x using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [add_mul, mul_add, coeff_add_apply, trace_add, ha, hb]
  | single a A =>
    induction y using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add c e hc he => simp only [add_mul, mul_add, coeff_add_apply, trace_add, hc, he]
    | single b B =>
      simp only [single_mul_single, coeff_single', add_comm a b]
      split_ifs
      · exact trace_mul_comm A B
      · rfl

/-! ## Operators of the form `(I - E) ⊗ I + E ⊗ U` -/

/-- The action of `(I - E) ⊗ I + E ⊗ U` on a state `M`, rows the block and columns the extra
qubit: `M ↦ M + E M (U - I)ᵀ`. -/
def op (E : L) (U : Mat) (M : L) : L := M + E * M * single 0 (U - 1)ᵀ

lemma coeff_op (E : L) (U : Mat) (M : L) (n : ℤ) :
    (op E U M).coeff n = M.coeff n + (E * M).coeff n * (U - 1)ᵀ := by
  unfold op; rw [coeff_add_apply, coeff_mul_single0]

lemma unitary_aux (U : Mat) (hU : Uᴴ * U = 1) :
    (U - 1)ᵀ + ((U - 1)ᵀ)ᴴ + (U - 1)ᵀ * ((U - 1)ᵀ)ᴴ = 0 := by
  rw [conjTranspose_transpose_eq_transpose_conjTranspose, ← transpose_mul, ← transpose_add,
    ← transpose_add]
  have : U - 1 + (U - 1)ᴴ + (U - 1)ᴴ * (U - 1) = Uᴴ * U - 1 := by
    rw [conjTranspose_sub, conjTranspose_one]; noncomm_ring
  rw [this, hU, sub_self, transpose_zero]

/-- The Frobenius Gram coefficients are invariant under `(I - E) ⊗ I + E ⊗ U` for a
self-adjoint idempotent `E` and a unitary `U`. -/
theorem gram_op (E : L) (hE : adj E = E) (hEE : E * E = E) (U : Mat) (hU : Uᴴ * U = 1)
    (M : L) (k : ℤ) :
    trace ((adj (op E U M) * op E U M).coeff k) = trace ((adj M * M).coeff k) := by
  set D : L := single 0 (U - 1)ᵀ with hD
  set D' : L := single 0 ((U - 1)ᵀ)ᴴ with hD'
  have hadjD : adj D = D' := by rw [hD, hD', adj_single, neg_zero]
  have hadj : adj (op E U M) = adj M + D' * adj M * E := by
    simp only [op, adj_add, adj_mul, hE, mul_assoc, adj_single, neg_zero, hD']
  set Y := adj M * E * M with hY
  have h1 : adj (op E U M) * op E U M = adj M * M + Y * D + D' * Y + D' * Y * D := by
    rw [hadj]
    simp only [op]
    calc (adj M + D' * adj M * E) * (M + E * M * D)
        = adj M * M + adj M * E * M * D + D' * (adj M * E * M)
          + D' * adj M * (E * E) * M * D := by noncomm_ring
      _ = _ := by rw [hEE, hY]; noncomm_ring
  have hW : D + D' + D * D' = 0 := by
    rw [hD, hD', single_mul_single, add_zero, ← AddMonoidAlgebra.single_add,
      ← AddMonoidAlgebra.single_add, unitary_aux U hU, AddMonoidAlgebra.single_zero]
  rw [h1]
  simp only [coeff_add_apply, trace_add]
  have e1 : trace ((D' * Y).coeff k) = trace ((Y * D').coeff k) := tr_comm _ _ _
  have e2 : trace ((D' * Y * D).coeff k) = trace ((Y * (D * D')).coeff k) := by
    rw [mul_assoc D' Y D, tr_comm D' (Y * D), mul_assoc]
  have e3 : trace ((Y * D).coeff k) + trace ((Y * D').coeff k) + trace ((Y * (D * D')).coeff k)
      = 0 := by
    rw [← trace_add, ← trace_add, ← coeff_add_apply, ← coeff_add_apply, ← mul_add, ← mul_add,
      hW, mul_zero]
    simp
  rw [e1, e2]
  linear_combination e3

/-! ## Evaluation on the unit circle -/

/-- `n ↦ e^{i n θ} I` as a monoid homomorphism. -/
def wHom (θ : ℝ) : Multiplicative ℤ →* Mat where
  toFun n := scalar (Fin 2) (Complex.exp (((Multiplicative.toAdd n : ℤ) : ℂ) * θ * I))
  map_one' := by simp
  map_mul' a b := by
    rw [← map_mul, ← Complex.exp_add]; congr 2; simp only [toAdd_mul]; push_cast; ring

/-- Evaluation at `w = e^{iθ}`. -/
def ev (θ : ℝ) : L →+* Mat :=
  liftNCRingHom (RingHom.id Mat) (wHom θ)
    (fun x y => (scalar_commute _ (fun r => Commute.all _ r) x).symm)

lemma ev_single (θ : ℝ) (n : ℤ) (A : Mat) :
    ev θ (single n A) = Complex.exp ((n : ℂ) * θ * I) • A := by
  simp only [ev, liftNCRingHom_single, RingHom.id_apply, wHom, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

lemma ev_single0 (θ : ℝ) (A : Mat) : ev θ (single 0 A) = A := by
  rw [ev_single]; simp

lemma ev_op (θ : ℝ) (E : L) (U : Mat) (M : L) :
    ev θ (op E U M) = ev θ M + ev θ E * ev θ M * (U - 1)ᵀ := by
  rw [op, map_add, map_mul, map_mul, ev_single0]

/-! ## The block data -/

/-- `v = (1, -i)`. -/
def v : Fin 2 → ℂ := ![1, -I]
/-- `v̄ = (1, i)`. -/
def vb : Fin 2 → ℂ := ![1, I]
/-- `I/2`. -/
def A0 : Mat := !![1/2, 0; 0, 1/2]
/-- `v vᵀ / 4`. -/
def A2 : Mat := !![1/4, -I/4; -I/4, -1/4]
/-- `v̄ v̄ᵀ / 4`. -/
def Am : Mat := !![1/4, I/4; I/4, -1/4]
/-- `P(w) = I/2 + (v vᵀ w² + v̄ v̄ᵀ w⁻²)/4`. -/
def Phat : L := single 0 A0 + single 2 A2 + single (-2) Am
/-- `Z = diag(1, -1)`. -/
def Zm : Mat := !![1, 0; 0, -1]
/-- The swap of the two basis vectors. -/
def Xm : Mat := !![0, 1; 1, 0]
/-- `Π = |t⟩⟨t|`. -/
def Pim : Mat := !![0, 0; 0, 1]
/-- `Π` as a constant Laurent polynomial. -/
def PiHat : L := single 0 Pim

/-- `F_K = (I - P) ⊗ I + P ⊗ K`. -/
def F (K : Mat) : L → L := op Phat K
/-- `Q_R = (I - Π) ⊗ I + Π ⊗ R`. -/
def Q (R : Mat) : L → L := op PiHat R

lemma I3 : I ^ 3 = -I := by rw [pow_succ, I_sq]; ring
lemma I4 : I ^ 4 = 1 := by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, I_sq]; norm_num

macro "inorm" : tactic => `(tactic| (ring_nf; (try simp only [Complex.I_sq, I3, I4]); (try ring_nf)))

macro "mat2" : tactic => `(tactic| (ext i j; fin_cases i <;> fin_cases j <;>
  (try simp [Matrix.mul_apply, Fin.sum_univ_two, A0, A2, Am, Zm, Xm, Pim, map_ofNat, map_inv₀,
    map_div₀]) <;> (try ring_nf) <;>
  (try simp [Complex.I_sq]) <;> (try ring_nf)))

lemma cmap_add (A B : Mat) :
    (A + B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) + B.map (starRingEnd ℂ) :=
  Matrix.map_add _ (map_add _) A B

lemma cmap_mul (A B : Mat) :
    (A * B).map (starRingEnd ℂ) = A.map (starRingEnd ℂ) * B.map (starRingEnd ℂ) :=
  Matrix.map_mul

lemma A_00 : A0 * A0 + A2 * Am + Am * A2 = A0 := by mat2
lemma A_02 : A0 * A2 + A2 * A0 = A2 := by mat2
lemma A_0m : A0 * Am + Am * A0 = Am := by mat2
lemma A_22 : A2 * A2 = 0 := by mat2
lemma A_mm : Am * Am = 0 := by mat2

lemma Phat_idem : Phat * Phat = Phat := by
  have h : Phat * Phat = single 0 (A0 * A0 + A2 * Am + Am * A2) + single 2 (A0 * A2 + A2 * A0)
      + single (-2) (A0 * Am + Am * A0) + single 4 (A2 * A2) + single (-4) (Am * Am) := by
    simp only [Phat, add_mul, mul_add, single_mul_single, AddMonoidAlgebra.single_add]
    norm_num only
    abel
  rw [h, A_00, A_02, A_0m, A_22, A_mm, AddMonoidAlgebra.single_zero, AddMonoidAlgebra.single_zero, add_zero, add_zero]
  rfl

lemma adj_Phat : adj Phat = Phat := by
  have h0 : A0ᴴ = A0 := by mat2
  have h2 : A2ᴴ = Am := by mat2
  have hm : Amᴴ = A2 := by mat2
  simp only [Phat, adj_add, adj_single, h0, h2, hm, neg_zero, neg_neg]
  abel

lemma adj_PiHat : adj PiHat = PiHat := by
  have : Pimᴴ = Pim := by mat2
  rw [PiHat, adj_single, neg_zero, this]

lemma PiHat_idem : PiHat * PiHat = PiHat := by
  have : Pim * Pim = Pim := by mat2
  rw [PiHat, single_mul_single, add_zero, this]

lemma coeff_PhatM (M : L) (n : ℤ) :
    (Phat * M).coeff n = A0 * M.coeff n + A2 * M.coeff (n - 2) + Am * M.coeff (n + 2) := by
  simp only [Phat, add_mul, coeff_add_apply, coeff_single_mul']
  rw [sub_zero, sub_neg_eq_add]

lemma coeff_PiM (M : L) (n : ℤ) : (PiHat * M).coeff n = Pim * M.coeff n := by
  rw [PiHat, coeff_single_mul', sub_zero]

/-! ## The symmetries (b), (c) and the support -/

/-- Condition (b): `M_{-n} = Z M_n`. -/
def SymmZ (M : L) : Prop := ∀ n, M.coeff (-n) = Zm * M.coeff n

/-- Condition (c): the second column of `M_n` is the conjugate of the first column of `M_{-n}`,
written as `M_n X = conj M_{-n}`. -/
def ConjX (M : L) : Prop := ∀ n, M.coeff n * Xm = (M.coeff (-n)).map (starRingEnd ℂ)

/-- Support in the odd integers of absolute value at most `d`. -/
def Bounded (M : L) (d : ℤ) : Prop := ∀ n, M.coeff n ≠ 0 → Odd n ∧ -d ≤ n ∧ n ≤ d

/-- `U` maps the real plane `V = {(p, p̄)}` to itself, in the form `Uᵀ X = X Ūᵀ`. -/
def PresV (U : Mat) : Prop := Uᵀ * Xm = Xm * (U.map (starRingEnd ℂ))ᵀ

lemma Bounded.zero_of {M : L} {d : ℤ} (h : Bounded M d) {n : ℤ} (hn : d < n ∨ n < -d) :
    M.coeff n = 0 := by
  by_contra h'
  obtain ⟨_, h1, h2⟩ := h n h'
  omega

lemma symm_op {E M : L} (U : Mat) (hM : SymmZ M) (hEM : SymmZ (E * M)) : SymmZ (op E U M) := by
  intro n
  rw [coeff_op, coeff_op, hM n, hEM n, mul_add, mul_assoc]

lemma presV_sub {U : Mat} (hU : PresV U) :
    (U - 1)ᵀ * Xm = Xm * ((U - 1)ᵀ).map (starRingEnd ℂ) := by
  have : ((U - 1)ᵀ).map (starRingEnd ℂ) = (U.map (starRingEnd ℂ))ᵀ - 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply]
  rw [this, transpose_sub, transpose_one, sub_mul, mul_sub, hU, one_mul, mul_one]

lemma conj_op {E M : L} {U : Mat} (hU : PresV U) (hM : ConjX M) (hEM : ConjX (E * M)) :
    ConjX (op E U M) := by
  intro n
  rw [coeff_op, coeff_op, add_mul, hM n, mul_assoc, presV_sub hU, ← mul_assoc, hEM n,
    cmap_add, cmap_mul]

lemma symm_PhatM {M : L} (hM : SymmZ M) : SymmZ (Phat * M) := by
  have h0 : A0 * Zm = Zm * A0 := by mat2
  have h2 : A2 * Zm = Zm * Am := by mat2
  have hm : Am * Zm = Zm * A2 := by mat2
  intro n
  rw [coeff_PhatM, coeff_PhatM, show -n - 2 = -(n + 2) by ring, show -n + 2 = -(n - 2) by ring,
    hM n, hM (n + 2), hM (n - 2), ← mul_assoc, ← mul_assoc, ← mul_assoc, h0, h2, hm]
  simp only [mul_add, mul_assoc]
  abel

lemma conj_PhatM {M : L} (hM : ConjX M) : ConjX (Phat * M) := by
  have h0 : A0.map (starRingEnd ℂ) = A0 := by mat2
  have h2 : A2.map (starRingEnd ℂ) = Am := by mat2
  have hm : Am.map (starRingEnd ℂ) = A2 := by mat2
  intro n
  have e1 := hM n
  have e2 := hM (n - 2)
  have e3 := hM (n + 2)
  rw [show -(n - 2) = -n + 2 by ring] at e2
  rw [show -(n + 2) = -n - 2 by ring] at e3
  rw [coeff_PhatM, coeff_PhatM, add_mul, add_mul, mul_assoc, mul_assoc, mul_assoc, e1, e2, e3,
    cmap_add, cmap_add, cmap_mul, cmap_mul, cmap_mul, h0, h2, hm]
  abel

lemma symm_PiM {M : L} (hM : SymmZ M) : SymmZ (PiHat * M) := by
  have h : Pim * Zm = Zm * Pim := by mat2
  intro n
  rw [coeff_PiM, coeff_PiM, hM n, ← mul_assoc, ← mul_assoc, h]

lemma conj_PiM {M : L} (hM : ConjX M) : ConjX (PiHat * M) := by
  have h : Pim.map (starRingEnd ℂ) = Pim := by mat2
  intro n
  rw [coeff_PiM, coeff_PiM, mul_assoc, hM n, cmap_mul, h]

lemma symm_F {M : L} (K : Mat) (hM : SymmZ M) : SymmZ (F K M) := symm_op K hM (symm_PhatM hM)
lemma symm_Q {M : L} (R : Mat) (hM : SymmZ M) : SymmZ (Q R M) := symm_op R hM (symm_PiM hM)
lemma conj_F {M : L} {K : Mat} (hK : PresV K) (hM : ConjX M) : ConjX (F K M) :=
  conj_op hK hM (conj_PhatM hM)
lemma conj_Q {M : L} {R : Mat} (hR : PresV R) (hM : ConjX M) : ConjX (Q R M) :=
  conj_op hR hM (conj_PiM hM)

lemma gram_F (K : Mat) (hK : Kᴴ * K = 1) (M : L) (k : ℤ) :
    trace ((adj (F K M) * F K M).coeff k) = trace ((adj M * M).coeff k) :=
  gram_op Phat adj_Phat Phat_idem K hK M k

lemma gram_Q (R : Mat) (hR : Rᴴ * R = 1) (M : L) (k : ℤ) :
    trace ((adj (Q R M) * Q R M).coeff k) = trace ((adj M * M).coeff k) :=
  gram_op PiHat adj_PiHat PiHat_idem R hR M k

lemma bounded_Q {M : L} {d : ℤ} (R : Mat) (h : Bounded M d) : Bounded (Q R M) d := by
  intro n hn
  apply h n
  intro h0
  apply hn
  rw [Q, coeff_op, coeff_PiM, h0]; simp

lemma bounded_F {M : L} {d : ℤ} (K : Mat) (h : Bounded M d) : Bounded (F K M) (d + 2) := by
  intro n hn
  by_cases h1 : M.coeff n = 0
  · by_cases h2 : M.coeff (n - 2) = 0
    · by_cases h3 : M.coeff (n + 2) = 0
      · exfalso; apply hn; rw [F, coeff_op, coeff_PhatM, h1, h2, h3]; simp
      · obtain ⟨⟨k, hk⟩, hb⟩ := h _ h3
        exact ⟨⟨k - 1, by omega⟩, by omega⟩
    · obtain ⟨⟨k, hk⟩, hb⟩ := h _ h2
      exact ⟨⟨k + 1, by omega⟩, by omega⟩
  · obtain ⟨ho, hb⟩ := h _ h1
    exact ⟨ho, by omega⟩

lemma vecMul_A2 : vecMul v A2 = 0 := by
  ext j; fin_cases j <;> simp [v, A2, vecMul, dotProduct, Fin.sum_univ_two] <;> inorm

lemma top_F {M : L} {d : ℤ} (K : Mat) (h : Bounded M d) : vecMul v ((F K M).coeff (d + 2)) = 0 := by
  have e1 : M.coeff (d + 2) = 0 := h.zero_of (by omega)
  have e2 : M.coeff (d + 2 + 2) = 0 := h.zero_of (by omega)
  rw [F, coeff_op, coeff_PhatM, e1, e2, show d + 2 - 2 = d by ring]
  simp only [mul_zero, zero_add, add_zero]
  rw [← vecMul_vecMul, ← vecMul_vecMul, vecMul_A2, zero_vecMul, zero_vecMul]

/-! ## Admissibility -/

/-- Admissibility of degree `d`: conditions (a) to (d), with (a) as the coefficient identities
`∑_n tr(M_nᴴ M_{n+k}) = [k = 0]` (see `gram_sum`). -/
structure Adm (M : L) (d : ℤ) : Prop where
  odd : Odd d
  bdd : Bounded M d
  gram : ∀ k, trace ((adj M * M).coeff k) = if k = 0 then 1 else 0
  symm : SymmZ M
  cnj : ConjX M
  top : vecMul v (M.coeff d) = 0

/-- The coefficients of the Gram polynomial as finite sums. -/
lemma gram_sum (M : L) (S : Finset ℤ) (hS : ∀ n ∉ S, M.coeff n = 0) (k : ℤ) :
    trace ((adj M * M).coeff k) = ∑ n ∈ S, trace ((M.coeff n)ᴴ * M.coeff (n + k)) := by
  classical
  have hadj : adj M = ∑ n ∈ S, single (-n) (M.coeff n)ᴴ := by
    apply adj_ext; intro m
    rw [coeff_adj, coeff_sum, Finset.sum_apply']
    simp only [coeff_single']
    rw [Finset.sum_eq_single (-m)]
    · simp
    · intro b _ hb; rw [if_neg]; intro h; apply hb; omega
    · intro h; simp [hS _ h]
  rw [hadj, Finset.sum_mul, coeff_sum, Finset.sum_apply', trace_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_single_mul', show k - -n = n + k by ring]

/-- The identity (a) in the form `∑_{n ∈ supp M} tr(M_nᴴ M_{n+k}) = [k = 0]`. -/
lemma gram_eq_support_sum (M : L) (k : ℤ) :
    trace ((adj M * M).coeff k) = ∑ n ∈ M.coeff.support, trace ((M.coeff n)ᴴ * M.coeff (n + k)) :=
  gram_sum M _ (fun n hn => by simpa using hn) k

lemma bounded_support {M : L} {d : ℤ} (h : Bounded M d) :
    ∀ n ∉ Finset.Icc (-d) d, M.coeff n = 0 := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  exact h.zero_of (by omega)

lemma gram_top {M : L} {d : ℤ} (h : Bounded M d) :
    trace ((adj M * M).coeff (2 * d)) = trace ((M.coeff (-d))ᴴ * M.coeff d) := by
  rw [gram_sum M _ (bounded_support h), Finset.sum_eq_single (-d)]
  · rw [show -d + 2 * d = d by ring]
  · intro b hb hne
    rw [Finset.mem_Icc] at hb
    rw [h.zero_of (n := b + 2 * d) (by omega), mul_zero, trace_zero]
  · intro hn
    rw [Finset.mem_Icc] at hn
    rw [h.zero_of (n := -d) (by omega), conjTranspose_zero, zero_mul, trace_zero]

lemma gram_top2 {M : L} {d : ℤ} (h : Bounded M d) (hd : Odd d) (h3 : 3 ≤ d) :
    trace ((adj M * M).coeff (2 * d - 2)) = trace ((M.coeff (-d))ᴴ * M.coeff (d - 2))
      + trace ((M.coeff (-(d - 2)))ᴴ * M.coeff d) := by
  rw [gram_sum M _ (bounded_support h), Finset.sum_eq_add (-d) (-(d - 2)) (by omega)]
  · rw [show -d + (2 * d - 2) = d - 2 by ring, show -(d - 2) + (2 * d - 2) = d by ring]
  · intro c hc hne
    rw [Finset.mem_Icc] at hc
    by_cases h1 : M.coeff c = 0
    · rw [h1, conjTranspose_zero, zero_mul, trace_zero]
    · obtain ⟨⟨a, ha⟩, _⟩ := h c h1
      obtain ⟨b, hb⟩ := hd
      rw [h.zero_of (n := c + (2 * d - 2)) (by omega), mul_zero, trace_zero]
  · intro hn; rw [Finset.mem_Icc] at hn; omega
  · intro hn; rw [Finset.mem_Icc] at hn; omega

/-! ## Reflections of the real plane `V` -/


/-- A reflection of the real plane `V = {(p, p̄)}`, extended complex-linearly, or the
identity: `K = I` or `K = [[0, b], [b̄, 0]]` with `|b| = 1`. -/
def IsRefl (K : Mat) : Prop := K = 1 ∨ ∃ b : ℂ, normSq b = 1 ∧ K = !![0, b; conj b, 0]

lemma mul_conj_one {b : ℂ} (hb : normSq b = 1) : b * conj b = 1 := by
  rw [Complex.mul_conj, hb]; simp

lemma conj_mul_one {b : ℂ} (hb : normSq b = 1) : conj b * b = 1 := by
  rw [mul_comm, mul_conj_one hb]

lemma IsRefl.herm {K : Mat} (h : IsRefl K) : Kᴴ = K := by
  rcases h with rfl | ⟨b, hb, rfl⟩
  · exact conjTranspose_one
  · ext i j; fin_cases i <;> fin_cases j <;> simp

lemma IsRefl.sq {K : Mat} (h : IsRefl K) : K * K = 1 := by
  rcases h with rfl | ⟨b, hb, rfl⟩
  · exact one_mul 1
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, mul_conj_one hb, conj_mul_one hb]

lemma IsRefl.unitary {K : Mat} (h : IsRefl K) : Kᴴ * K = 1 := by
  rw [h.herm, h.sq]

lemma IsRefl.presV {K : Mat} (h : IsRefl K) : PresV K := by
  rcases h with rfl | ⟨b, hb, rfl⟩
  · simp [PresV]
  · unfold PresV
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Xm]

/-- A non-identity reflection is the swap `X` conjugated by a unitary on the extra qubit, so
`F_K` and `Q_K` cost one call of the controlled NOT. -/
lemma IsRefl.conj_swap {K : Mat} (h : IsRefl K) :
    K = 1 ∨ ∃ B : Mat, Bᴴ * B = 1 ∧ K = B * Xm * Bᴴ := by
  rcases h with rfl | ⟨b, hb, rfl⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨!![1, 0; 0, conj b], ?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, mul_conj_one hb, conj_mul_one hb]
    · ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Xm]

/-- Equal-length vectors of `V` are related by a reflection of `V` (or the identity). -/
lemma reflect (g h : Fin 2 → ℂ) (hg : g 1 = conj (g 0)) (hh : h 1 = conj (h 0))
    (hn : normSq (g 0) = normSq (h 0)) : ∃ K, IsRefl K ∧ K *ᵥ g = h := by
  by_cases g0 : g 0 = 0
  · have h0 : h 0 = 0 := by
      rw [g0, map_zero] at hn; exact normSq_eq_zero.mp hn.symm
    refine ⟨1, Or.inl rfl, ?_⟩
    rw [one_mulVec]; ext j; fin_cases j <;> simp [g0, h0, hg, hh]
  · have hc : conj (g 0) ≠ 0 := by simpa using g0
    refine ⟨!![0, h 0 / conj (g 0); conj (h 0 / conj (g 0)), 0], Or.inr ⟨_, ?_, rfl⟩, ?_⟩
    · rw [map_div₀, normSq_conj, ← hn, div_self]; exact (normSq_pos.mpr g0).ne'
    · ext j; fin_cases j
      · simp [mulVec, dotProduct, Fin.sum_univ_two, hg, div_mul_cancel₀ _ hc]
      · simp [mulVec, dotProduct, Fin.sum_univ_two, hh, map_div₀, div_mul_cancel₀ _ g0]

/-! ## The lemma: one step of degree reduction -/

lemma rowV {M : L} (hs : SymmZ M) (hc : ConjX M) (n : ℤ) :
    M.coeff n 0 1 = conj (M.coeff n 0 0) ∧ M.coeff n 1 1 = -conj (M.coeff n 1 0) := by
  have h := hc n
  rw [hs n] at h
  have e1 := congrFun (congrFun h 0) 0
  have e2 := congrFun (congrFun h 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.map_apply, Xm, Zm, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.empty_val', Matrix.cons_val_fin_one, mul_one, one_mul, mul_zero, zero_mul, add_zero,
    zero_add, neg_mul, map_neg] at e1 e2
  exact ⟨e1, e2⟩

lemma top_form {X : Mat} (h2 : ∀ j, X 1 j = -I * X 0 j) :
    X = !![X 0 0, X 0 1; -I * X 0 0, -I * X 0 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h2]

lemma Md_form {X : Mat} (h1 : X 0 1 = conj (X 0 0)) (h2 : ∀ j, X 1 j = -I * X 0 j) :
    X = !![X 0 0, conj (X 0 0); -I * X 0 0, -I * conj (X 0 0)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]

lemma Mdm_form {X : Mat} (h1 : X 0 1 = conj (X 0 0)) (h2 : X 1 1 = -conj (X 1 0)) :
    X = !![X 0 0, conj (X 0 0); X 1 0, -conj (X 1 0)] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2]

lemma gram2_re (y a b : ℂ) :
    2 * (trace ((Zm * !![y, conj y; -I * y, -I * conj y])ᴴ * !![a, conj a; b, -conj b])
      + trace ((Zm * !![a, conj a; b, -conj b])ᴴ * !![y, conj y; -I * y, -I * conj y])).re
      = normSq (2 * y + (a - I * b)) - normSq (a - I * b - 2 * y) := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, Zm, normSq_apply]; ring

lemma gramtop_re (a b : ℂ) :
    (trace ((Zm * !![a, conj a; b, -conj b])ᴴ * !![a, conj a; b, -conj b])).re
      = 2 * normSq a - 2 * normSq b := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, Zm, normSq_apply]; ring

lemma gram1_re (y0 y1 : ℂ) :
    (trace ((!![y0, y1; -I * y0, -I * y1])ᴴ * !![y0, y1; -I * y0, -I * y1])
      + trace ((Zm * !![y0, y1; -I * y0, -I * y1])ᴴ * (Zm * !![y0, y1; -I * y0, -I * y1]))).re
      = normSq (2 * y0) + normSq (2 * y1) := by
  simp [trace, Matrix.mul_apply, Fin.sum_univ_two, Zm, normSq_apply]; ring

lemma top_rows {X : Mat} (h : vecMul v X = 0) (j : Fin 2) : X 1 j = -I * X 0 j := by
  have e := congrFun h j
  simp [vecMul, dotProduct, Fin.sum_univ_two, v] at e
  linear_combination (norm := inorm) I * e

lemma A2_mul_of_top {X : Mat} (h : vecMul v X = 0) : A2 * X = 0 := by
  ext i j
  have e := top_rows h j
  fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two, A2, e] <;> inorm

lemma bounded_shrink {N : L} {d : ℤ} (hb : Bounded N (d + 2)) (hs : SymmZ N) (hd : Odd d)
    (h1 : N.coeff d = 0) (h2 : N.coeff (d + 2) = 0) : Bounded N (d - 2) := by
  intro n hn
  obtain ⟨⟨a, ha⟩, hlo, hhi⟩ := hb n hn
  obtain ⟨b, hb'⟩ := hd
  have hm1 : N.coeff (-d) = 0 := by rw [hs, h1, mul_zero]
  have hm2 : N.coeff (-(d + 2)) = 0 := by rw [hs, h2, mul_zero]
  refine ⟨⟨a, ha⟩, ?_, ?_⟩
  · by_contra hc
    have : n = -d ∨ n = -(d + 2) := by omega
    rcases this with rfl | rfl
    · exact hn hm1
    · exact hn hm2
  · by_contra hc
    have : n = d ∨ n = d + 2 := by omega
    rcases this with rfl | rfl
    · exact hn h1
    · exact hn h2

lemma vmv_mul (x : Fin 2 → ℂ) (B : Mat) : vecMulVec v x * Bᵀ = vecMulVec v (B *ᵥ x) := by
  ext i j; simp [vecMulVec, Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two]; ring

lemma kill_top (Md Mdm K : Mat) (g h : Fin 2 → ℂ) (hMd1 : ∀ j, Md 1 j = -I * Md 0 j)
    (hg : g = fun j => 2 * Md 0 j + (Mdm 0 j - I * Mdm 1 j))
    (hh : h = fun j => Mdm 0 j - I * Mdm 1 j - 2 * Md 0 j) (hK : K *ᵥ g = h) :
    Md + (A0 * Md + A2 * Mdm + Am * 0) * (K - 1)ᵀ = 0 := by
  have hsum : A0 * Md + A2 * Mdm + Am * 0 = vecMulVec v ((1 / 4 : ℂ) • g) := by
    rw [hg]; ext i j; fin_cases i <;>
      simp [-Matrix.cons_mul, A0, A2, vecMulVec, v, Matrix.mul_apply, Fin.sum_univ_two, hMd1] <;>
      inorm
  have hMd : Md = vecMulVec v (fun j => Md 0 j) := by
    ext i j; fin_cases i <;> simp [vecMulVec, v, hMd1]
  rw [hsum, vmv_mul, sub_mulVec, one_mulVec, mulVec_smul, hK]
  conv_lhs => rw [hMd]
  ext i j
  simp only [vecMulVec, Matrix.of_apply, Matrix.add_apply, Matrix.zero_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, hg, hh]
  ring

/-- **Lemma.** An admissible `M` of degree `d ≥ 3` is mapped by `Q_R F_K` to an admissible state
of degree `d - 2`, for suitable reflections (or identities) `K` and `R` of the real plane `V`. -/
theorem peel {M : L} {d : ℤ} (hM : Adm M d) (h3 : 3 ≤ d) :
    ∃ K R, IsRefl K ∧ IsRefl R ∧ Adm (Q R (F K M)) (d - 2) := by
  set Md := M.coeff d with hMd
  set Mdm := M.coeff (d - 2) with hMdm
  have hMd1 : ∀ j, Md 1 j = -I * Md 0 j := top_rows hM.top
  obtain ⟨hy, -⟩ := rowV hM.symm hM.cnj d
  obtain ⟨ha, hb⟩ := rowV hM.symm hM.cnj (d - 2)
  rw [← hMd] at hy
  rw [← hMdm] at ha hb
  -- the vectors `4g` and `4h` of the proof
  set g : Fin 2 → ℂ := fun j => 2 * Md 0 j + (Mdm 0 j - I * Mdm 1 j) with hg
  set h : Fin 2 → ℂ := fun j => (Mdm 0 j - I * Mdm 1 j) - 2 * Md 0 j with hh
  have hgV : g 1 = conj (g 0) := by
    simp only [hg, hy, ha, hb, map_add, map_sub, map_mul, conj_I, map_ofNat, conj_conj]; ring
  have hhV : h 1 = conj (h 0) := by
    simp only [hh, hy, ha, hb, map_add, map_sub, map_mul, conj_I, map_ofNat, conj_conj]; ring
  have hgram := hM.gram (2 * d - 2)
  rw [if_neg (by omega), gram_top2 hM.bdd hM.odd h3, hM.symm, hM.symm, ← hMd, ← hMdm] at hgram
  have hnorm : normSq (g 0) = normSq (h 0) := by
    have e := gram2_re (Md 0 0) (Mdm 0 0) (Mdm 1 0)
    rw [← Md_form hy hMd1, ← Mdm_form ha hb, hgram, Complex.zero_re, mul_zero] at e
    simp only [hg, hh]
    linarith
  obtain ⟨K, hK, hKg⟩ := reflect g h hgV hhV hnorm
  set χ := F K M with hχ
  have hd2 : M.coeff (d + 2) = 0 := hM.bdd.zero_of (by omega)
  have hd4 : M.coeff (d + 2 + 2) = 0 := hM.bdd.zero_of (by omega)
  have hχd : χ.coeff d = 0 := by
    rw [hχ, F, coeff_op, coeff_PhatM, hd2, ← hMd, ← hMdm]
    exact kill_top Md Mdm K g h hMd1 hg hh hKg
  have hχd2 : χ.coeff (d + 2) = 0 := by
    rw [hχ, F, coeff_op, coeff_PhatM, hd2, hd4, show d + 2 - 2 = d by ring, ← hMd,
      A2_mul_of_top hM.top]
    simp
  have hχs : SymmZ χ := symm_F K hM.symm
  have hχc : ConjX χ := conj_F hK.presV hM.cnj
  have hχb : Bounded χ (d - 2) :=
    bounded_shrink (bounded_F K hM.bdd) hχs hM.odd hχd hχd2
  have hχg : ∀ k, trace ((adj χ * χ).coeff k) = if k = 0 then 1 else 0 :=
    fun k => (gram_F K hK.unitary M k).trans (hM.gram k)
  have hodd : Odd (d - 2) := by
    obtain ⟨b, hb⟩ := hM.odd; exact ⟨b - 1, by omega⟩
  set C := χ.coeff (d - 2) with hC
  obtain ⟨ca, cb⟩ := rowV hχs hχc (d - 2)
  rw [← hC] at ca cb
  have hab : normSq (C 0 0) = normSq (C 1 0) := by
    have e := hχg (2 * (d - 2))
    rw [if_neg (by omega), gram_top hχb, hχs, ← hC] at e
    have e' := gramtop_re (C 0 0) (C 1 0)
    rw [← Mdm_form ca cb, e, Complex.zero_re] at e'
    linarith
  obtain ⟨R, hR, hRg⟩ := reflect (fun j => -I * C 1 j) (fun j => -C 0 j)
    (by simp only [cb, map_mul, map_neg, conj_I]; ring) (by simp only [ca, map_neg])
    (by simp [hab])
  refine ⟨K, R, hK, hR, ⟨hodd, bounded_Q R hχb, fun k => (gram_Q R hR.unitary χ k).trans (hχg k),
    symm_Q R hχs, conj_Q hR.presV hχc, ?_⟩⟩
  rw [Q, coeff_op, coeff_PiM, ← hC]
  ext j
  have e := congrFun hRg j
  simp only [mulVec, dotProduct, Fin.sum_univ_two] at e
  fin_cases j <;>
    simp [vecMul, dotProduct, Fin.sum_univ_two, v, Pim, Matrix.mul_apply, Matrix.one_apply] at e ⊢ <;>
    linear_combination (norm := inorm) e

/-! ## Iteration -/

/-- `|s⟩ ⊗ a = ((v w + v̄ w⁻¹)/2) aᵀ`. -/
def sOf (a : Fin 2 → ℂ) : L :=
  single 1 ((1 / 2 : ℂ) • vecMulVec v a) + single (-1) ((1 / 2 : ℂ) • vecMulVec vb a)

lemma coeff_sOf_zero (a : Fin 2 → ℂ) {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ -1) : (sOf a).coeff n = 0 := by
  simp [sOf, coeff_single', Ne.symm h1, Ne.symm h2]

lemma bounded_one {M : L} (h : Bounded M 1) {n : ℤ} (h1 : n ≠ 1) (h2 : n ≠ -1) :
    M.coeff n = 0 := by
  by_contra hc
  obtain ⟨⟨a, ha⟩, h3, h4⟩ := h n hc
  omega

/-- An admissible state of degree one is `|s⟩ ⊗ a₀` with a unit vector `a₀`. -/
lemma base {M : L} (hM : Adm M 1) :
    M = sOf (fun j => 2 * M.coeff 1 0 j) ∧
      normSq (2 * M.coeff 1 0 0) + normSq (2 * M.coeff 1 0 1) = 1 := by
  have hr := top_rows hM.top
  have hm : M.coeff (-1) = Zm * M.coeff 1 := hM.symm 1
  constructor
  · apply adj_ext; intro n
    by_cases h1 : n = 1
    · subst h1
      simp only [sOf, coeff_add_apply, coeff_single', if_pos rfl, if_neg (by norm_num : (-1:ℤ) ≠ 1),
        add_zero]
      ext i j; fin_cases i <;> simp [v, vecMulVec, hr] <;> ring
    · by_cases h2 : n = -1
      · subst h2
        simp only [sOf, coeff_add_apply, coeff_single', if_pos rfl,
          if_neg (by norm_num : (1:ℤ) ≠ -1), zero_add, hm]
        ext i j; fin_cases i <;> simp [vb, vecMulVec, hr, Zm, Matrix.mul_apply, Fin.sum_univ_two]
          <;> ring
      · rw [coeff_sOf_zero _ h1 h2, bounded_one hM.bdd h1 h2]
  · have e := hM.gram 0
    rw [if_pos rfl, gram_sum M {1, -1} (fun n hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact bounded_one hM.bdd hn.1 hn.2), Finset.sum_pair (by norm_num), add_zero, add_zero,
      hm] at e
    have e' := gram1_re (M.coeff 1 0 0) (M.coeff 1 0 1)
    rw [← top_form hr, e, Complex.one_re] at e'
    linarith

lemma op_op (E : L) (hEE : E * E = E) (U : Mat) (hU : U * U = 1) (M : L) :
    op E U (op E U M) = M := by
  have key : ∀ D : L, D + (D + D * D) = 0 → M + E * M * D + E * (M + E * M * D) * D = M := by
    intro D hDD
    calc M + E * M * D + E * (M + E * M * D) * D
        = M + E * M * D + E * M * D + (E * E) * M * (D * D) := by noncomm_ring
      _ = M + E * M * (D + (D + D * D)) := by rw [hEE, mul_add, mul_add, add_assoc, add_assoc]
      _ = M := by rw [hDD, mul_zero, add_zero]
  apply key
  rw [single_mul_single, add_zero, ← AddMonoidAlgebra.single_add, ← AddMonoidAlgebra.single_add,
    ← transpose_mul, ← transpose_add, ← transpose_add]
  have : (U - 1) + ((U - 1) + (U - 1) * (U - 1)) = U * U - 1 := by noncomm_ring
  rw [this, hU, sub_self, transpose_zero, AddMonoidAlgebra.single_zero]

/-- The circuit `F_{K_1} Q_{R_1} ⋯ F_{K_m} Q_{R_m}`, the head of the list acting last. -/
def circ : List (Mat × Mat) → L → L
  | [], M => M
  | p :: l, M => F p.1 (Q p.2 (circ l M))

/-- Peeling `m` times: an admissible state of degree `2m + 1` is a circuit with `m` pairs of
reflections (or identities) applied to `|s⟩ ⊗ a₀`, `a₀` a unit vector. -/
theorem peel_all (m : ℕ) : ∀ M : L, Adm M (2 * m + 1) →
    ∃ (a : Fin 2 → ℂ) (ops : List (Mat × Mat)), ops.length = m ∧
      (∀ p ∈ ops, IsRefl p.1 ∧ IsRefl p.2) ∧ normSq (a 0) + normSq (a 1) = 1 ∧
      M = circ ops (sOf a) := by
  induction m with
  | zero =>
    intro M hM
    rw [show (2 * ((0 : ℕ) : ℤ) + 1) = 1 by norm_num] at hM
    obtain ⟨h1, h2⟩ := base hM
    exact ⟨_, [], rfl, by simp, h2, h1⟩
  | succ m ih =>
    intro M hM
    obtain ⟨K, R, hK, hR, hA⟩ := peel hM (by push_cast; omega)
    rw [show (2 * ((m + 1 : ℕ) : ℤ) + 1) - 2 = 2 * (m : ℤ) + 1 by push_cast; ring] at hA
    obtain ⟨a, ops, hlen, hops, ha, heq⟩ := ih _ hA
    refine ⟨a, (K, R) :: ops, by simp [hlen], ?_, ha, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hK, hR⟩
      · exact hops p hp
    · show M = op Phat K (op PiHat R (circ ops (sOf a)))
      rw [← heq]
      show M = op Phat K (op PiHat R (op PiHat R (op Phat K M)))
      rw [op_op PiHat PiHat_idem R hR.sq, op_op Phat Phat_idem K hK.sq]

/-! ## The phase sequence as an admissible state -/

lemma coeff_sOf_one (a : Fin 2 → ℂ) : (sOf a).coeff 1 = (1 / 2 : ℂ) • vecMulVec v a := by
  simp [sOf, coeff_single']

lemma coeff_sOf_neg (a : Fin 2 → ℂ) : (sOf a).coeff (-1) = (1 / 2 : ℂ) • vecMulVec vb a := by
  simp [sOf, coeff_single']

/-- `|s⟩ ⊗ a` is admissible of degree one when `a = (p, p̄)` is a unit vector. -/
lemma adm_sOf (a : Fin 2 → ℂ) (ha : a 1 = conj (a 0)) (hn : normSq (a 0) + normSq (a 1) = 1) :
    Adm (sOf a) 1 where
  odd := odd_one
  bdd := by
    intro n hn'
    by_cases h1 : n = 1
    · subst h1; exact ⟨odd_one, by norm_num⟩
    · by_cases h2 : n = -1
      · subst h2; exact ⟨⟨-1, by norm_num⟩, by norm_num⟩
      · exact absurd (coeff_sOf_zero a h1 h2) hn'
  gram := by
    intro k
    rw [gram_sum (sOf a) {1, -1} (fun n hn => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      exact coeff_sOf_zero a hn.1 hn.2), Finset.sum_pair (by norm_num)]
    by_cases k0 : k = 0
    · subst k0
      rw [if_pos rfl, add_zero, add_zero, coeff_sOf_one, coeff_sOf_neg]
      refine Eq.trans (b := ((normSq (a 0) + normSq (a 1) : ℝ) : ℂ)) ?_ (by rw [hn]; simp)
      apply Complex.ext <;>
        simp [trace, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, v, vb, normSq_apply] <;> ring
    · rw [if_neg k0]
      by_cases k2 : k = 2
      · subst k2
        rw [coeff_sOf_zero a (n := 1 + 2) (by norm_num) (by norm_num),
          show (-1 : ℤ) + 2 = 1 by norm_num, coeff_sOf_one, coeff_sOf_neg, mul_zero, trace_zero,
          zero_add]
        apply Complex.ext <;>
          simp [trace, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, v, vb] <;> ring
      · by_cases k3 : k = -2
        · subst k3
          rw [coeff_sOf_zero a (n := -1 + -2) (by norm_num) (by norm_num),
            show (1 : ℤ) + -2 = -1 by norm_num, coeff_sOf_one, coeff_sOf_neg, mul_zero,
            trace_zero, add_zero]
          apply Complex.ext <;>
            simp [trace, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, v, vb] <;> ring
        · rw [coeff_sOf_zero a (n := 1 + k) (by omega) (by omega),
            coeff_sOf_zero a (n := -1 + k) (by omega) (by omega)]
          simp
  symm := by
    intro n
    by_cases h1 : n = 1
    · subst h1; rw [coeff_sOf_one, coeff_sOf_neg]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, v, vb, Zm, map_ofNat]
    · by_cases h2 : n = -1
      · subst h2; rw [neg_neg, coeff_sOf_one, coeff_sOf_neg]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, v, vb, Zm, map_ofNat]
      · rw [coeff_sOf_zero a h1 h2, coeff_sOf_zero a (n := -n) (by omega) (by omega), mul_zero]
  cnj := by
    intro n
    by_cases h1 : n = 1
    · subst h1; rw [coeff_sOf_one, coeff_sOf_neg]
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, v, vb, Xm, ha, map_ofNat]
    · by_cases h2 : n = -1
      · subst h2; rw [neg_neg, coeff_sOf_one, coeff_sOf_neg]
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, v, vb, Xm, ha, map_ofNat]
      · rw [coeff_sOf_zero a h1 h2, coeff_sOf_zero a (n := -n) (by omega) (by omega)]
        simp
  top := by
    rw [coeff_sOf_one]
    ext j; fin_cases j <;> simp [vecMul, dotProduct, Fin.sum_univ_two, vecMulVec, v] <;> inorm

lemma adm_step {M : L} {d : ℤ} (hM : Adm M d) {K R : Mat} (hK : Kᴴ * K = 1) (hKV : PresV K)
    (hR : Rᴴ * R = 1) (hRV : PresV R) : Adm (F K (Q R M)) (d + 2) where
  odd := hM.odd.add_even even_two
  bdd := bounded_F K (bounded_Q R hM.bdd)
  gram k := by rw [gram_F K hK, gram_Q R hR]; exact hM.gram k
  symm := symm_F K (symm_Q R hM.symm)
  cnj := conj_F hKV (conj_Q hRV hM.cnj)
  top := top_F K (bounded_Q R hM.bdd)

/-- The phase gate `diag(e^{iα}, e^{-iα})` on the extra qubit. -/
def ph (α : ℝ) : Mat := diagonal ![exp (α * I), exp ((-α : ℝ) * I)]

lemma conj_cexp (x : ℝ) : conj (exp (x * I)) = exp ((-x : ℝ) * I) := by
  rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I]; congr 1; push_cast; ring

lemma conj_cexp' (x : ℝ) : conj (exp (x * I)) = exp (-(x * I)) := by
  rw [conj_cexp]; congr 1; push_cast; ring

lemma conj_cexp_neg (x : ℝ) : conj (exp (-(x * I))) = exp (x * I) := by
  rw [show -((x : ℂ) * I) = ((-x : ℝ) : ℂ) * I by push_cast; ring, conj_cexp, neg_neg]

lemma ph_unitary (α : ℝ) : (ph α)ᴴ * ph α = 1 := by
  have e : ∀ x : ℝ, conj (exp (x * I)) * exp (x * I) = 1 := by
    intro x
    rw [← normSq_eq_conj_mul_self, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]; simp
  rw [ph, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1; funext i
  fin_cases i <;>
    simp only [Pi.star_apply, Complex.star_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, Fin.zero_eta, Fin.mk_one, Fin.isValue] <;> exact e _

lemma ph_presV (α : ℝ) : PresV (ph α) := by
  unfold PresV
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ph, Xm, Matrix.mul_apply, Fin.sum_univ_two, conj_cexp, conj_cexp', conj_cexp_neg]

/-- `1/√2`. -/
def r2 : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

/-- The initial state `|s⟩ ⊗ (1, 1)/√2` followed by the phase sequence; the head of the list is
the last pair `(α_m, β_m)`. -/
def prep : List (ℝ × ℝ) → L
  | [] => sOf fun _ => r2
  | p :: l => F (ph p.1) (Q (ph p.2) (prep l))

lemma adm_prep (l : List (ℝ × ℝ)) : Adm (prep l) (2 * l.length + 1) := by
  induction l with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, mul_zero, zero_add, prep]
    apply adm_sOf
    · simp [r2, Complex.conj_ofReal]
    · simp only [r2, normSq_ofReal]
      have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
      have h0 : Real.sqrt 2 ≠ 0 := by positivity
      field_simp
      nlinarith [h]
  | cons p l ih =>
    have := adm_step ih (ph_unitary p.1) (ph_presV p.1) (ph_unitary p.2) (ph_presV p.2)
    have e : (2 * (((p :: l).length : ℕ) : ℤ) + 1) = 2 * (l.length : ℤ) + 1 + 2 := by
      simp only [List.length_cons]; push_cast; ring
    rw [e]; exact this

/-! ## Evaluation at `w = e^{iθ}`: the actual block circuit -/

/-- `p(θ) = cos θ · u + sin θ · t`. -/
def pv (θ : ℝ) : Fin 2 → ℂ := ![(Real.cos θ : ℂ), (Real.sin θ : ℂ)]

/-- `P(θ) = |p⟩⟨p|` on the block. -/
def Pθ (θ : ℝ) : Mat := vecMulVec (pv θ) (pv θ)

lemma exp_re_im (x : ℝ) : exp (x * I) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

lemma exp_int (n : ℤ) (θ : ℝ) : exp ((n : ℂ) * θ * I) = exp (((n * θ : ℝ) : ℂ) * I) := by
  congr 1; push_cast; ring

/-- `P(e^{iθ}) = |p(θ)⟩⟨p(θ)|`. -/
theorem ev_Phat (θ : ℝ) : ev θ Phat = Pθ θ := by
  have hcs : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have c2 : Real.cos ((2 : ℤ) * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    push_cast; rw [Real.cos_two_mul]; nlinarith [Real.cos_sq_add_sin_sq θ]
  have s2 : Real.sin ((2 : ℤ) * θ) = 2 * Real.sin θ * Real.cos θ := by
    push_cast; rw [Real.sin_two_mul]
  have c2' : Real.cos ((-2 : ℤ) * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by
    rw [show ((-2 : ℤ) : ℝ) * θ = -((2 : ℤ) * θ) by push_cast; ring, Real.cos_neg, c2]
  have s2' : Real.sin ((-2 : ℤ) * θ) = -(2 * Real.sin θ * Real.cos θ) := by
    rw [show ((-2 : ℤ) : ℝ) * θ = -((2 : ℤ) * θ) by push_cast; ring, Real.sin_neg, s2]
  rw [Phat, map_add, map_add, ev_single, ev_single, ev_single, exp_int, exp_int, exp_int,
    exp_re_im, exp_re_im, exp_re_im, c2, s2, c2', s2']
  ext i j; fin_cases i <;> fin_cases j <;> simp [A0, A2, Am, Pθ, pv, vecMulVec] <;>
    first
    | (inorm; done)
    | linear_combination (norm := inorm) (-1 / 2 : ℂ) * hcs
    | linear_combination (norm := inorm) (1 / 2 : ℂ) * hcs

lemma ev_PiHat (θ : ℝ) : ev θ PiHat = Pim := ev_single0 θ Pim

/-- `|s⟩ ⊗ a` evaluates to `p(θ) aᵀ`. -/
theorem ev_sOf (θ : ℝ) (a : Fin 2 → ℂ) : ev θ (sOf a) = vecMulVec (pv θ) a := by
  rw [sOf, map_add, ev_single, ev_single, exp_int, exp_int, exp_re_im, exp_re_im]
  ext i j; fin_cases i <;>
    simp [vecMulVec, v, vb, pv, Real.cos_neg, Real.sin_neg] <;> inorm

/-- `F_K` at `w = e^{iθ}`: `X ↦ X + P(θ) X (K - I)ᵀ`. -/
def Fθ (θ : ℝ) (K X : Mat) : Mat := X + Pθ θ * X * (K - 1)ᵀ

/-- `Q_R` on the block: `X ↦ X + Π X (R - I)ᵀ`. -/
def Qθ (R X : Mat) : Mat := X + Pim * X * (R - 1)ᵀ

/-- The block circuit `F_{K_1} Q_{R_1} ⋯ F_{K_m} Q_{R_m}`. -/
def circθ (θ : ℝ) : List (Mat × Mat) → Mat → Mat
  | [], X => X
  | p :: l, X => Fθ θ p.1 (Qθ p.2 (circθ θ l X))

lemma ev_circ (θ : ℝ) (ops : List (Mat × Mat)) (M : L) :
    ev θ (circ ops M) = circθ θ ops (ev θ M) := by
  induction ops with
  | nil => rfl
  | cons p l ih =>
    show ev θ (op Phat p.1 (op PiHat p.2 (circ l M))) = Fθ θ p.1 (Qθ p.2 (circθ θ l (ev θ M)))
    rw [ev_op, ev_op, ev_Phat, ev_PiHat, ih]; rfl

/-- `V_σ = e^{iσα_m P} e^{iσβ_m Π} ⋯ e^{iσα_1 P} e^{iσβ_1 Π}` on the block, the head of the
list being `(α_m, β_m)`; `e^{iφP} = I + (e^{iφ} - 1) P`. -/
def Vs (θ σ : ℝ) : List (ℝ × ℝ) → Mat
  | [] => 1
  | p :: l => (1 + (exp (((σ * p.1 : ℝ) : ℂ) * I) - 1) • Pθ θ) *
      (1 + (exp (((σ * p.2 : ℝ) : ℂ) * I) - 1) • Pim) * Vs θ σ l

/-- The signs `+1, -1` of the two columns. -/
def sg : Fin 2 → ℝ := ![1, -1]

/-- The pair `(V₊ p ⊗ |0⟩ + V₋ p ⊗ |1⟩)/√2`: column `j` is `V_{sg j} p / √2`. -/
def pairState (θ : ℝ) (l : List (ℝ × ℝ)) : Mat :=
  Matrix.of fun i j => r2 * (Vs θ (sg j) l *ᵥ pv θ) i

lemma col_op (A Y : Mat) (c : Fin 2 → ℂ) (i j : Fin 2) :
    (Y + A * Y * (diagonal c - 1)ᵀ : Mat) i j = ((1 + (c j - 1) • A) *ᵥ fun k => Y k j) i := by
  simp only [Matrix.add_apply, Matrix.mul_apply, transpose_apply, Matrix.sub_apply,
    diagonal_apply, Matrix.one_apply, mulVec, dotProduct, Matrix.smul_apply, smul_eq_mul,
    Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;> simp <;> ring

lemma ev_prep (θ : ℝ) (l : List (ℝ × ℝ)) : ev θ (prep l) = pairState θ l := by
  induction l with
  | nil =>
    rw [prep, ev_sOf]
    ext i j; simp [pairState, Vs, vecMulVec, mul_comm]
  | cons p l ih =>
    show ev θ (op Phat (ph p.1) (op PiHat (ph p.2) (prep l))) = _
    rw [ev_op, ev_op, ih, ev_Phat, ev_PiHat]
    unfold ph
    ext i j
    simp only [col_op]
    have hc : ∀ (x : ℝ) (j : Fin 2),
        ![exp ((x : ℂ) * I), exp (((-x : ℝ) : ℂ) * I)] j = exp (((sg j * x : ℝ) : ℂ) * I) := by
      intro x j; fin_cases j <;> simp [sg]
    have hfun : (fun k => pairState θ l k j) = r2 • (Vs θ (sg j) l *ᵥ pv θ) := rfl
    rw [hfun, hc, hc, mulVec_smul, mulVec_smul]
    simp only [pairState, Matrix.of_apply, Vs, ← mulVec_mulVec, Pi.smul_apply, smul_eq_mul]

/-- **Block theorem.** For every list of phase pairs `(α_j, β_j)`, `m` of them, there are a unit
vector `a₀` and `m` pairs `(K_j, R_j)` of reflections of the real plane `V` (or identities)
such that, for every angle `θ`, the block circuit `F_{K_1} Q_{R_1} ⋯ F_{K_m} Q_{R_m}` maps
`p(θ) ⊗ a₀` to `(V₊ p(θ) ⊗ |0⟩ + V₋ p(θ) ⊗ |1⟩)/√2`. -/
theorem block_transfer (l : List (ℝ × ℝ)) :
    ∃ (a : Fin 2 → ℂ) (ops : List (Mat × Mat)), ops.length = l.length ∧
      (∀ p ∈ ops, IsRefl p.1 ∧ IsRefl p.2) ∧ normSq (a 0) + normSq (a 1) = 1 ∧
      ∀ θ : ℝ, circθ θ ops (vecMulVec (pv θ) a) = pairState θ l := by
  obtain ⟨a, ops, hlen, hops, ha, heq⟩ := peel_all l.length (prep l) (adm_prep l)
  refine ⟨a, ops, hlen, hops, ha, fun θ => ?_⟩
  rw [← ev_sOf, ← ev_circ, ← heq, ev_prep]

/-! ## Theorem 6: the failure probability -/

lemma map_gate (c : ℂ) (A : Mat) (hA : ∀ i j, conj (A i j) = A i j) :
    (1 + (c - 1) • A).map (starRingEnd ℂ) = 1 + (conj c - 1) • A := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.one_apply, hA]

lemma Vs_neg (θ σ : ℝ) (l : List (ℝ × ℝ)) :
    Vs θ (-σ) l = (Vs θ σ l).map (starRingEnd ℂ) := by
  have hP : ∀ i j, conj (Pθ θ i j) = Pθ θ i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Pθ, pv, vecMulVec, Complex.conj_ofReal]
  have hPi : ∀ i j, conj (Pim i j) = Pim i j := by
    intro i j; fin_cases i <;> fin_cases j <;> simp [Pim]
  induction l with
  | nil => simp [Vs]
  | cons p l ih =>
    simp only [Vs]
    rw [ih, Matrix.map_mul, Matrix.map_mul, map_gate _ _ hP, map_gate _ _ hPi, conj_cexp,
      conj_cexp, neg_mul, neg_mul]

/-- **Theorem 6, block form.** The circuit of `block_transfer` has, at every angle `θ`, failure
probability `‖(⟨u| ⊗ I) M‖²` equal to `|⟨u|V₊ p(θ)⟩|²`, the failure probability of the
phase-oracle state `ψ = V₊ |s⟩`. For search, `|s⟩ = p(θ)` with `sin²θ = k/N`. -/
theorem theorem6 (l : List (ℝ × ℝ)) :
    ∃ (a : Fin 2 → ℂ) (ops : List (Mat × Mat)), ops.length = l.length ∧
      (∀ p ∈ ops, IsRefl p.1 ∧ IsRefl p.2) ∧ normSq (a 0) + normSq (a 1) = 1 ∧
      ∀ θ : ℝ, normSq (circθ θ ops (vecMulVec (pv θ) a) 0 0)
          + normSq (circθ θ ops (vecMulVec (pv θ) a) 0 1) = normSq ((Vs θ 1 l *ᵥ pv θ) 0) := by
  obtain ⟨a, ops, hlen, hops, ha, heq⟩ := block_transfer l
  refine ⟨a, ops, hlen, hops, ha, fun θ => ?_⟩
  rw [heq]
  have hneg : (Vs θ (-1) l *ᵥ pv θ) 0 = conj ((Vs θ 1 l *ᵥ pv θ) 0) := by
    rw [Vs_neg]
    simp [mulVec, dotProduct, Fin.sum_univ_two, pv, Complex.conj_ofReal]
  have hr : normSq r2 = 1 / 2 := by
    simp only [r2, normSq_ofReal]
    have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    have h0 : Real.sqrt 2 ≠ 0 := by positivity
    field_simp
    nlinarith [h]
  have e0 : pairState θ l 0 0 = r2 * (Vs θ 1 l *ᵥ pv θ) 0 := by simp [pairState, sg]
  have e1 : pairState θ l 0 1 = r2 * conj ((Vs θ 1 l *ᵥ pv θ) 0) := by
    rw [← hneg]; simp [pairState, sg]
  rw [e0, e1, normSq_mul, normSq_mul, normSq_conj, hr]; ring

/-- The angle of search with `k` marked items out of `N`: `sin²θ = k/N`. -/
lemma search_angle (k N : ℕ) (hk : k ≤ N) (hN : 0 < N) :
    Real.sin (Real.arcsin (Real.sqrt (k / N))) ^ 2 = k / N := by
  have h0 : (0 : ℝ) ≤ k / N := by positivity
  have h1 : (k : ℝ) / N ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast hk
  rw [Real.sin_arcsin (by linarith [Real.sqrt_nonneg ((k : ℝ) / N)])
    (Real.sqrt_le_one.mpr h1), Real.sq_sqrt h0]

/-! ## Non-vacuity -/

/-- Admissibility is not trivial: the zero state violates (a). -/
lemma not_adm_zero (d : ℤ) : ¬ Adm 0 d := by
  intro h
  have := h.gram 0
  simp at this

/-- The hypotheses of the iteration hold: every phase sequence gives an admissible state. -/
example : Adm (prep [(Real.pi / 2, Real.pi / 2)]) 3 := by
  simpa using adm_prep [(Real.pi / 2, Real.pi / 2)]

/-- The conclusion of `block_transfer` has content: for `m = 1` and `α₁ = β₁ = π/2` no product
state `p(θ) ⊗ a` equals the target pair at both `θ = 0` and `θ = π/2`, so the circuit cannot
consist of identities only. -/
theorem block_content :
    ¬ ∃ a : Fin 2 → ℂ, ∀ θ : ℝ,
      vecMulVec (pv θ) a = pairState θ [(Real.pi / 2, Real.pi / 2)] := by
  rintro ⟨a, ha⟩
  have h0 := congrFun (congrFun (ha 0) 0) 0
  have h1 := congrFun (congrFun (ha (Real.pi / 2)) 1) 0
  simp [pairState, Vs, Pθ, pv, Pim, sg, vecMulVec, mulVec, dotProduct, Fin.sum_univ_two,
    Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply] at h0 h1
  rw [h0] at h1
  have hr : (r2 : ℂ).re ≠ 0 := by simp [r2]
  have := congrArg Complex.im h1
  simp [r2] at this

/-! ## Two projectors on a general space (Theorem 7) -/

section General

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- `(I - A) ⊗ I + A ⊗ U` on `E ⊗ ℂ²`, a state written as its two components `x 0, x 1 ∈ E`. -/
def opE (A : E →ₗ[ℂ] E) (U : Mat) (x : Fin 2 → E) : Fin 2 → E :=
  fun j => x j + ∑ k, (U - 1) j k • A (x k)

/-- The circuit `F_{K_1} Q_{R_1} ⋯ F_{K_m} Q_{R_m}` on `E ⊗ ℂ²`, with `F_K` built from `P` and
`Q_R` from `Π`. -/
def circE (P Pt : E →ₗ[ℂ] E) : List (Mat × Mat) → (Fin 2 → E) → (Fin 2 → E)
  | [], x => x
  | p :: l, x => opE P p.1 (opE Pt p.2 (circE P Pt l x))

/-- `V_σ = e^{iσα_m P} e^{iσβ_m Π} ⋯ e^{iσα_1 P} e^{iσβ_1 Π}` on `E`. -/
def VE (P Pt : E →ₗ[ℂ] E) (σ : ℝ) : List (ℝ × ℝ) → (E →ₗ[ℂ] E)
  | [] => LinearMap.id
  | p :: l => (LinearMap.id + (exp (((σ * p.1 : ℝ) : ℂ) * I) - 1) • P) ∘ₗ
      (LinearMap.id + (exp (((σ * p.2 : ℝ) : ℂ) * I) - 1) • Pt) ∘ₗ VE P Pt σ l

/-- The vector `p = cos θ · u + sin θ · t` of a block. -/
def pE (θ : ℝ) (u t : E) : E := (Real.cos θ : ℂ) • u + (Real.sin θ : ℂ) • t

/-- The consequence of Jordan's lemma on two projectors that is used: there are finitely many
pairs `(u_i, t_i)` and angles `θ_i` with `P u_i = cos θ_i p_i`, `P t_i = sin θ_i p_i`,
`Π u_i = 0`, `Π t_i = t_i` for `p_i = cos θ_i u_i + sin θ_i t_i`, and the range of `P` lies in
the span of the `p_i`. Jordan's lemma [C. Jordan, Essai sur la géométrie à n dimensions, Bull.
Soc. Math. France 3 (1875) 103-174] gives an orthogonal decomposition of a finite-dimensional
Hilbert space into subspaces of dimension at most two invariant under both projectors; on a
two-dimensional block `u, t` is an orthonormal basis with `Π = |t⟩⟨t|` and `P = |p⟩⟨p|`, and a
one-dimensional block inside the range of `P` is spanned by `p = u` (`θ = 0`, `t = 0`) or by
`p = t` (`θ = π/2`, `u = 0`). -/
def JordanData (P Pt : E →ₗ[ℂ] E) : Prop :=
  ∃ (n : ℕ) (u t : Fin n → E) (θ : Fin n → ℝ),
    (∀ i, P (u i) = (Real.cos (θ i) : ℂ) • pE (θ i) (u i) (t i) ∧
      P (t i) = (Real.sin (θ i) : ℂ) • pE (θ i) (u i) (t i) ∧ Pt (u i) = 0 ∧ Pt (t i) = t i) ∧
    ∀ ψ, P ψ = ψ → ψ ∈ Submodule.span ℂ (Set.range fun i => pE (θ i) (u i) (t i))

/-- The embedding of the block coordinates `(x_u, x_t)` into `E`. -/
def emb (u t : E) (x : Fin 2 → ℂ) : E := x 0 • u + x 1 • t

lemma emb_add (u t : E) (x y : Fin 2 → ℂ) : emb u t (x + y) = emb u t x + emb u t y := by
  simp only [emb, Pi.add_apply, add_smul]; abel

lemma emb_smul (u t : E) (c : ℂ) (x : Fin 2 → ℂ) : emb u t (c • x) = c • emb u t x := by
  simp only [emb, Pi.smul_apply, smul_eq_mul, mul_smul, smul_add]

lemma emb_fsum (u t : E) (c : Fin 2 → ℂ) (x : Fin 2 → Fin 2 → ℂ) :
    emb u t (∑ k, c k • x k) = ∑ k, c k • emb u t (x k) := by
  simp only [Fin.sum_univ_two, emb_add, emb_smul]

lemma emb_smul' (u t : E) (c : ℂ) (w : Fin 2 → ℂ) : emb u t (fun k => c * w k) = c • emb u t w :=
  emb_smul u t c w

lemma smul_mv (c : ℂ) (B : Mat) (y : Fin 2 → ℂ) : (c • B) *ᵥ y = c • (B *ᵥ y) := by
  ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two] <;> ring

section Block

variable {P Pt : E →ₗ[ℂ] E} {θ : ℝ} {u t : E}

lemma P_emb (hu : P u = (Real.cos θ : ℂ) • pE θ u t) (ht : P t = (Real.sin θ : ℂ) • pE θ u t)
    (x : Fin 2 → ℂ) : P (emb u t x) = emb u t (Pθ θ *ᵥ x) := by
  simp only [emb, map_add, map_smul, hu, ht, pE, Pθ, mulVec, dotProduct, vecMulVec, pv,
    Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, smul_add, smul_smul]
  module

lemma Pi_emb (hu : Pt u = 0) (ht : Pt t = t) (x : Fin 2 → ℂ) :
    Pt (emb u t x) = emb u t (Pim *ᵥ x) := by
  simp [emb, hu, ht, Pim, mulVec, dotProduct, Fin.sum_univ_two]

/-- Columns of a block state, embedded in `E`. -/
def embS (u t : E) (X : Mat) : Fin 2 → E := fun j => emb u t (fun i => X i j)

lemma opE_emb {A : E →ₗ[ℂ] E} {B : Mat} (hA : ∀ x, A (emb u t x) = emb u t (B *ᵥ x))
    (U X : Mat) : opE A U (embS u t X) = embS u t (X + B * X * (U - 1)ᵀ) := by
  funext j
  simp only [opE, embS, hA]
  have e : (fun i => (X + B * X * (U - 1)ᵀ : Mat) i j)
      = (fun i => X i j) + ∑ k, (U - 1) j k • (B *ᵥ fun i => X i k) := by
    funext i
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, mulVec, dotProduct, Fin.sum_univ_two, transpose_apply,
        Finset.sum_apply, Matrix.one_apply] <;> ring
  rw [e, emb_add, emb_fsum]

lemma circE_emb (hu : P u = (Real.cos θ : ℂ) • pE θ u t) (ht : P t = (Real.sin θ : ℂ) • pE θ u t)
    (hu' : Pt u = 0) (ht' : Pt t = t) (ops : List (Mat × Mat)) (X : Mat) :
    circE P Pt ops (embS u t X) = embS u t (circθ θ ops X) := by
  induction ops with
  | nil => rfl
  | cons p l ih =>
    simp only [circE, circθ, Fθ, Qθ, ih]
    rw [opE_emb (Pi_emb hu' ht'), opE_emb (P_emb hu ht)]

lemma VE_emb (hu : P u = (Real.cos θ : ℂ) • pE θ u t) (ht : P t = (Real.sin θ : ℂ) • pE θ u t)
    (hu' : Pt u = 0) (ht' : Pt t = t) (σ : ℝ) (l : List (ℝ × ℝ)) (x : Fin 2 → ℂ) :
    VE P Pt σ l (emb u t x) = emb u t (Vs θ σ l *ᵥ x) := by
  have gate : ∀ {A : E →ₗ[ℂ] E} {B : Mat}, (∀ y, A (emb u t y) = emb u t (B *ᵥ y)) →
      ∀ (c : ℂ) (y : Fin 2 → ℂ),
        (LinearMap.id + c • A : E →ₗ[ℂ] E) (emb u t y) = emb u t ((1 + c • B) *ᵥ y) := by
    intro A B hA c y
    rw [LinearMap.add_apply, LinearMap.id_apply, LinearMap.smul_apply, hA, add_mulVec,
      one_mulVec, smul_mv, emb_add, emb_smul]
  induction l generalizing x with
  | nil => simp [VE, Vs]
  | cons p l ih =>
    simp only [VE, Vs, LinearMap.comp_apply, ih, ← mulVec_mulVec, gate (Pi_emb hu' ht'),
      gate (P_emb hu ht)]

end Block

lemma opE_add (A : E →ₗ[ℂ] E) (U : Mat) (x y : Fin 2 → E) :
    opE A U (x + y) = opE A U x + opE A U y := by
  funext j
  simp only [opE, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  abel

lemma opE_zero (A : E →ₗ[ℂ] E) (U : Mat) : opE A U 0 = 0 := by
  funext j; simp [opE]

lemma opE_smul (A : E →ₗ[ℂ] E) (U : Mat) (s : ℂ) (x : Fin 2 → E) :
    opE A U (s • x) = s • opE A U x := by
  funext j
  simp only [opE, Pi.smul_apply, map_smul, smul_add, Finset.smul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => smul_comm _ _ _

lemma circE_add (P Pt : E →ₗ[ℂ] E) (ops : List (Mat × Mat)) (x y : Fin 2 → E) :
    circE P Pt ops (x + y) = circE P Pt ops x + circE P Pt ops y := by
  induction ops with
  | nil => rfl
  | cons p l ih => simp only [circE, ih, opE_add]

lemma circE_zero (P Pt : E →ₗ[ℂ] E) (ops : List (Mat × Mat)) : circE P Pt ops 0 = 0 := by
  induction ops with
  | nil => rfl
  | cons p l ih => simp only [circE, ih, opE_zero]

lemma circE_smul (P Pt : E →ₗ[ℂ] E) (ops : List (Mat × Mat)) (s : ℂ) (x : Fin 2 → E) :
    circE P Pt ops (s • x) = s • circE P Pt ops x := by
  induction ops with
  | nil => rfl
  | cons p l ih => simp only [circE, ih, opE_smul]

/-- The block statement transported to `E`: if `(a, ops)` satisfies the block identity at every
angle, then on every space with two projectors satisfying `JordanData` the circuit maps
`ψ ⊗ a` to `(V₊ψ ⊗ |0⟩ + V₋ψ ⊗ |1⟩)/√2` for every `ψ` in the range of `P`. -/
theorem general_of_block (l : List (ℝ × ℝ)) (a : Fin 2 → ℂ) (ops : List (Mat × Mat))
    (hblock : ∀ θ : ℝ, circθ θ ops (vecMulVec (pv θ) a) = pairState θ l)
    (P Pt : E →ₗ[ℂ] E) (hJ : JordanData P Pt) (ψ : E) (hψ : P ψ = ψ) :
    circE P Pt ops (fun j => a j • ψ) = fun j => r2 • VE P Pt (sg j) l ψ := by
  obtain ⟨n, u, t, θ, hblk, hspan⟩ := hJ
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (hspan ψ hψ)
  have hlin : ∀ (x : Fin n → Fin 2 → E),
      circE P Pt ops (∑ i, x i) = ∑ i, circE P Pt ops (x i) := fun x =>
    map_sum (AddMonoidHom.mk' (circE P Pt ops) (circE_add P Pt ops)) x Finset.univ
  have hstate : (fun j => a j • ∑ i, c i • pE (θ i) (u i) (t i))
      = ∑ i, c i • embS (u i) (t i) (vecMulVec (pv (θ i)) a) := by
    funext j
    rw [Finset.sum_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply]
    simp only [embS, emb, vecMulVec, pv, pE, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.head_cons]
    module
  rw [hstate, hlin]
  simp only [circE_smul]
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, map_sum, map_smul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  obtain ⟨hu, ht, hu', ht'⟩ := hblk i
  rw [circE_emb hu ht hu' ht', hblock]
  have hp : pE (θ i) (u i) (t i) = emb (u i) (t i) (pv (θ i)) := by
    simp [pE, emb, pv]
  rw [hp, VE_emb hu ht hu' ht']
  simp only [embS, pairState, Matrix.of_apply]
  rw [emb_smul', smul_comm]

/-- **Theorem 7.** For phases `(α_j, β_j)`, `m` of them, there are a unit vector `a₀ ∈ ℂ²` and
`m` pairs of reflections of the real plane `V` (or identities) `K_j, R_j`, determined by the
phases alone, such that for every complex vector space `E` with two maps `P, Π` satisfying
`JordanData` (a consequence of Jordan's lemma for two projectors) and every `ψ` in the range of
`P`, the circuit `F_{K_1} Q_{R_1} ⋯ F_{K_m} Q_{R_m}` maps `ψ ⊗ a₀` to
`(V₊ψ ⊗ |0⟩ + V₋ψ ⊗ |1⟩)/√2`. Each non-identity `K_j` or `R_j` is one call of the controlled
NOT on `P` or `Π`, conjugated by a unitary of the extra qubit (`IsRefl.conj_swap`). -/
theorem theorem7 (l : List (ℝ × ℝ)) :
    ∃ (a : Fin 2 → ℂ) (ops : List (Mat × Mat)), ops.length = l.length ∧
      (∀ p ∈ ops, IsRefl p.1 ∧ IsRefl p.2) ∧ normSq (a 0) + normSq (a 1) = 1 ∧
      ∀ (H : Type) [AddCommGroup H] [Module ℂ H] (P Pt : H →ₗ[ℂ] H), JordanData P Pt →
        ∀ ψ : H, P ψ = ψ →
          circE P Pt ops (fun j => a j • ψ) = fun j => r2 • VE P Pt (sg j) l ψ := by
  obtain ⟨a, ops, hlen, hops, ha, hblock⟩ := block_transfer l
  exact ⟨a, ops, hlen, hops, ha, fun H _ _ P Pt hJ ψ hψ =>
    general_of_block l a ops hblock P Pt hJ ψ hψ⟩

/-- `JordanData` is satisfiable: the block itself, `E = ℂ²` with `P = P(θ)` and `Π = |t⟩⟨t|`. -/
theorem jordanData_block (θ : ℝ) :
    JordanData (Matrix.mulVecLin (Pθ θ)) (Matrix.mulVecLin Pim) := by
  refine ⟨1, fun _ => ![1, 0], fun _ => ![0, 1], fun _ => θ, fun _ => ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · ext k; fin_cases k <;> simp [Pθ, pv, pE, mulVec, dotProduct, vecMulVec, Fin.sum_univ_two] <;>
      ring
  · ext k; fin_cases k <;> simp [Pθ, pv, pE, mulVec, dotProduct, vecMulVec, Fin.sum_univ_two] <;>
      ring
  · ext k; fin_cases k <;> simp [Pim, mulVec, dotProduct, Fin.sum_univ_two]
  · ext k; fin_cases k <;> simp [Pim, mulVec, dotProduct, Fin.sum_univ_two]
  · intro ψ hψ
    rw [← hψ]
    have hP : Matrix.mulVecLin (Pθ θ) ψ = (pv θ ⬝ᵥ ψ) • pE θ ![(1 : ℂ), 0] ![0, 1] := by
      ext k; fin_cases k <;>
        simp [Pθ, pv, pE, mulVec, dotProduct, vecMulVec, Fin.sum_univ_two] <;> ring
    rw [hP]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)

end General

end

end SmallErrorSearch.Transfer
