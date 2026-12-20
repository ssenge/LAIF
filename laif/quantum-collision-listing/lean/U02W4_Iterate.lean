import Mathlib

/-!
# Grover iteration over an abstract search space

State space `X → ℂ`, marked set `S`, uniform state, oracle reflection, diffusion, the iterate
`G S = diffuse ∘ oracleRefl S`, the exact amplitude law `sin ((2m+1) θ)`, norm preservation and
oracle call counting by a gate list.
-/

open scoped BigOperators ComplexConjugate

set_option linter.unusedSectionVars false

namespace U02W4

section
variable (X : Type*) [Fintype X] [DecidableEq X]

/-- The uniform state `x ↦ 1 / sqrt N`. -/
noncomputable def unif : X → ℂ := fun _ => (((1 : ℝ) / Real.sqrt (Fintype.card X) : ℝ) : ℂ)

end

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- Inner product `⟪φ, ψ⟫ = ∑ x, conj (φ x) * ψ x`. -/
def ip (φ ψ : X → ℂ) : ℂ := ∑ x, conj (φ x) * ψ x

/-- Squared norm `∑ x, ‖ψ x‖²`. -/
noncomputable def nsq (ψ : X → ℂ) : ℝ := ∑ x, ‖ψ x‖ ^ 2

/-- One oracle call: the phase flip on the marked set. -/
def oracleRefl (S : Finset X) (ψ : X → ℂ) : X → ℂ := fun x => if x ∈ S then -ψ x else ψ x

/-- Reflection about the uniform state. -/
noncomputable def diffuse (ψ : X → ℂ) : X → ℂ := fun x => 2 * ip (unif X) ψ * unif X x - ψ x

/-- The Grover iterate. -/
noncomputable def G (S : Finset X) (ψ : X → ℂ) : X → ℂ := diffuse (oracleRefl S ψ)

/-- Uniform state on the marked set. -/
noncomputable def goodUnif (S : Finset X) : X → ℂ :=
  fun x => if x ∈ S then (((1 : ℝ) / Real.sqrt S.card : ℝ) : ℂ) else 0

/-- Uniform state on the complement of the marked set. -/
noncomputable def badUnif (S : Finset X) : X → ℂ :=
  fun x => if x ∈ S then 0 else (((1 : ℝ) / Real.sqrt (Fintype.card X - S.card : ℝ) : ℝ) : ℂ)

/-- The Grover angle `θ = arcsin (sqrt (t / N))`. -/
noncomputable def theta (S : Finset X) : ℝ :=
  Real.arcsin (Real.sqrt ((S.card : ℝ) / Fintype.card X))

/-- Probability of measuring a marked element. -/
noncomputable def succProb (S : Finset X) (ψ : X → ℂ) : ℝ := ∑ x ∈ S, ‖ψ x‖ ^ 2

section facts
variable {S : Finset X} (h1 : 1 ≤ S.card)
include h1

lemma card_pos : 0 < Fintype.card X :=
  lt_of_lt_of_le h1 (Finset.card_le_univ S)

lemma tN_le : (S.card : ℝ) ≤ Fintype.card X := by exact_mod_cast Finset.card_le_univ S

lemma sin_theta : Real.sin (theta S) = Real.sqrt ((S.card : ℝ) / Fintype.card X) := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast card_pos h1
  unfold theta
  apply Real.sin_arcsin
  · exact le_trans (by norm_num) (Real.sqrt_nonneg _)
  · rw [Real.sqrt_le_one]
    rw [div_le_one hN]; exact tN_le h1

lemma cos_theta : Real.cos (theta S) = Real.sqrt (((Fintype.card X : ℝ) - S.card) / Fintype.card X) := by
  have hN : (0 : ℝ) < Fintype.card X := by exact_mod_cast card_pos h1
  unfold theta
  rw [Real.cos_arcsin, Real.sq_sqrt (by positivity)]
  congr 1
  field_simp

lemma sqrt_t_pos : 0 < Real.sqrt (S.card : ℝ) := by
  apply Real.sqrt_pos.2; exact_mod_cast h1

lemma sqrtN_pos : 0 < Real.sqrt (Fintype.card X : ℝ) := by
  apply Real.sqrt_pos.2; exact_mod_cast card_pos h1

lemma sin_mul : Real.sin (theta S) * (1 / Real.sqrt S.card) = 1 / Real.sqrt (Fintype.card X) := by
  rw [sin_theta h1, Real.sqrt_div (by positivity)]
  have := sqrt_t_pos h1
  have := sqrtN_pos h1
  field_simp

lemma cos_mul {x : X} (hx : x ∉ S) :
    Real.cos (theta S) * (1 / Real.sqrt ((Fintype.card X : ℝ) - S.card)) =
      1 / Real.sqrt (Fintype.card X) := by
  have hlt : (S.card : ℝ) < Fintype.card X := by
    have : S.card < Fintype.card X := by
      apply Finset.card_lt_univ_of_notMem hx
    exact_mod_cast this
  rw [cos_theta h1, Real.sqrt_div (by linarith)]
  have h2 : 0 < Real.sqrt ((Fintype.card X : ℝ) - S.card) := Real.sqrt_pos.2 (by linarith)
  have := sqrtN_pos h1
  field_simp

lemma sum_good : ∑ x, goodUnif S x = (Real.sqrt S.card : ℂ) := by
  have hp := sqrt_t_pos h1
  unfold goodUnif
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.sum_const,
    nsmul_eq_mul]
  have : (S.card : ℂ) = ((S.card : ℝ) : ℂ) := by simp
  rw [this]
  have hq : (Real.sqrt S.card) ^ 2 = S.card := Real.sq_sqrt (by positivity)
  rw [← Complex.ofReal_mul]
  congr 1
  field_simp
  exact hq.symm

lemma sum_bad : ∑ x, badUnif S x = (Real.sqrt ((Fintype.card X : ℝ) - S.card) : ℂ) := by
  unfold badUnif
  have hite : ∀ (x : X) (c : ℂ), (if x ∈ S then (0 : ℂ) else c) = if ¬ x ∈ S then c else 0 := by
    intro x c; by_cases hx : x ∈ S <;> simp [hx]
  simp_rw [hite]
  rw [← Finset.sum_filter]
  have hf : (Finset.univ.filter fun x : X => ¬ x ∈ S) = Sᶜ := by ext; simp
  rw [hf, Finset.sum_const, nsmul_eq_mul, Finset.card_compl]
  have hle := tN_le h1
  rw [Nat.cast_sub (Finset.card_le_univ S)]
  by_cases h0 : (Fintype.card X : ℝ) - S.card = 0
  · rw [h0]; simp
  · have hpos : 0 < (Fintype.card X : ℝ) - S.card := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    have hp := Real.sqrt_pos.2 hpos
    have hq := Real.sq_sqrt hpos.le
    have hc : ((Fintype.card X : ℂ) - (S.card : ℂ)) = (((Fintype.card X : ℝ) - S.card : ℝ) : ℂ) := by
      push_cast; ring
    rw [hc, ← Complex.ofReal_mul]
    congr 1
    field_simp
    exact hq.symm


/-- The vector `a • goodUnif + b • badUnif` with real coefficients. -/
noncomputable def vec (S : Finset X) (a b : ℝ) : X → ℂ :=
  fun x => (a : ℂ) * goodUnif S x + (b : ℂ) * badUnif S x

lemma unif_eq : unif X = vec S (Real.sin (theta S)) (Real.cos (theta S)) := by
  funext x
  unfold vec unif goodUnif badUnif
  by_cases hx : x ∈ S
  · simp only [hx, ite_true, mul_zero, add_zero]
    rw [← Complex.ofReal_mul, sin_mul h1]
  · simp only [hx, ite_false, mul_zero, zero_add]
    rw [← Complex.ofReal_mul, cos_mul h1 hx]

lemma oracle_vec (a b : ℝ) : oracleRefl S (vec S a b) = vec S (-a) b := by
  funext x
  unfold oracleRefl vec goodUnif badUnif
  by_cases hx : x ∈ S <;> simp [hx]

lemma ip_vec (a b : ℝ) :
    ip (unif X) (vec S a b) = ((a * Real.sin (theta S) + b * Real.cos (theta S) : ℝ) : ℂ) := by
  have hN := sqrtN_pos h1
  have hs : (1 / Real.sqrt (Fintype.card X)) * Real.sqrt S.card = Real.sin (theta S) := by
    rw [sin_theta h1, Real.sqrt_div (by positivity)]; ring
  have hc : (1 / Real.sqrt (Fintype.card X)) * Real.sqrt ((Fintype.card X : ℝ) - S.card) =
      Real.cos (theta S) := by
    rw [cos_theta h1, Real.sqrt_div (by linarith [tN_le h1])]; ring
  have : ip (unif X) (vec S a b) =
      (((1 / Real.sqrt (Fintype.card X) : ℝ) : ℂ)) *
        ((a : ℂ) * ∑ x, goodUnif S x + (b : ℂ) * ∑ x, badUnif S x) := by
    unfold ip unif vec
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      Complex.conj_ofReal]

  rw [this, sum_good h1, sum_bad h1]
  rw [← hs, ← hc]; push_cast; ring

lemma diffuse_vec (a b : ℝ) :
    diffuse (vec S a b) =
      vec S (2 * (a * Real.sin (theta S) + b * Real.cos (theta S)) * Real.sin (theta S) - a)
        (2 * (a * Real.sin (theta S) + b * Real.cos (theta S)) * Real.cos (theta S) - b) := by
  funext x
  unfold diffuse
  rw [ip_vec h1]
  unfold vec
  by_cases hx : x ∈ S
  · have e := sin_mul h1
    have e' : (((Real.sin (theta S) * (1 / Real.sqrt S.card) : ℝ)) : ℂ) =
        ((1 / Real.sqrt (Fintype.card X) : ℝ) : ℂ) := by rw [e]
    simp only [unif, goodUnif, badUnif, hx, ite_true, mul_zero, add_zero]
    rw [← e']; push_cast; ring
  · have e := cos_mul h1 hx
    have e' : (((Real.cos (theta S) * (1 / Real.sqrt ((Fintype.card X : ℝ) - S.card)) : ℝ)) : ℂ) =
        ((1 / Real.sqrt (Fintype.card X) : ℝ) : ℂ) := by rw [e]
    simp only [unif, goodUnif, badUnif, hx, ite_false, mul_zero, zero_add]
    rw [← e']; push_cast; ring

/-- One Grover step on amplitude coordinates. -/
lemma G_vec (a b : ℝ) :
    G S (vec S a b) =
      vec S (2 * (-a * Real.sin (theta S) + b * Real.cos (theta S)) * Real.sin (theta S) - -a)
        (2 * (-a * Real.sin (theta S) + b * Real.cos (theta S)) * Real.cos (theta S) - b) := by
  unfold G; rw [oracle_vec h1, diffuse_vec h1]

/-- Amplitude law of the Grover iterate: `G^m unif = sin((2m+1)θ) good + cos((2m+1)θ) bad`. -/
theorem grover_pow (m : ℕ) :
    (G S)^[m] (unif X) =
      vec S (Real.sin ((2 * m + 1) * theta S)) (Real.cos ((2 * m + 1) * theta S)) := by
  induction m with
  | zero => simpa using unif_eq h1
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, G_vec h1]
    set θ := theta S
    have hA : (2 * ((m + 1 : ℕ) : ℝ) + 1) * θ = (2 * m + 2) * θ + θ := by push_cast; ring
    have hB : (2 * (m : ℝ) + 1) * θ = (2 * m + 2) * θ - θ := by ring
    rw [hA, hB]
    simp only [Real.sin_add, Real.cos_add, Real.sin_sub, Real.cos_sub]
    refine congrArg₂ (vec S) ?_ ?_
    · linear_combination (2 * Real.cos ((2 * m + 2) * θ) * Real.sin θ) * Real.sin_sq_add_cos_sq θ
    · linear_combination (2 * Real.cos ((2 * m + 2) * θ) * Real.cos θ) * Real.sin_sq_add_cos_sq θ


/-- Success probability of the iterate: `sin² ((2m+1) θ)`. -/
theorem succProb_pow (m : ℕ) :
    succProb S ((G S)^[m] (unif X)) = Real.sin ((2 * m + 1) * theta S) ^ 2 := by
  rw [grover_pow h1]
  have hp := sqrt_t_pos h1
  have hq : (Real.sqrt S.card) ^ 2 = S.card := Real.sq_sqrt (by positivity)
  have : ∀ x ∈ S, ‖vec S (Real.sin ((2 * m + 1) * theta S)) (Real.cos ((2 * m + 1) * theta S)) x‖ ^ 2
      = Real.sin ((2 * m + 1) * theta S) ^ 2 / S.card := by
    intro x hx
    unfold vec goodUnif badUnif
    simp only [hx, ite_true, mul_zero, add_zero]
    rw [← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_pow, div_pow,
      hq]
    field_simp
  unfold succProb
  rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
  have : (0 : ℝ) < S.card := by exact_mod_cast h1
  field_simp

end facts

section unitary

lemma nsq_oracle (S : Finset X) (ψ : X → ℂ) : nsq (oracleRefl S ψ) = nsq ψ := by
  unfold nsq oracleRefl
  refine Finset.sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ S <;> simp [hx]

lemma nsq_diffuse (hN : 0 < Fintype.card X) (ψ : X → ℂ) : nsq (diffuse ψ) = nsq ψ := by
  set r : ℝ := 1 / Real.sqrt (Fintype.card X) with hr
  have hu : ∀ x, unif X x = (r : ℂ) := fun x => rfl
  have hNr : (Fintype.card X : ℝ) * r ^ 2 = 1 := by
    have : (0 : ℝ) < Fintype.card X := by exact_mod_cast hN
    rw [hr, div_pow, Real.sq_sqrt this.le]; field_simp
  set c : ℂ := ip (unif X) ψ with hc
  have hcc : conj c = ∑ x, (r : ℂ) * conj (ψ x) := by
    rw [hc]; unfold ip; rw [map_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [map_mul, Complex.conj_conj, hu]
  unfold nsq diffuse
  simp only [← hc]
  simp_rw [Complex.sq_norm, hu, Complex.normSq_sub]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1' : ∑ x : X, Complex.normSq (2 * c * (r : ℂ)) = 4 * Complex.normSq c := by
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [map_mul, Complex.normSq_ofReal]
    have : Complex.normSq (2 : ℂ) = 4 := by simp [Complex.normSq_apply]; norm_num
    rw [this]; linear_combination (4 * Complex.normSq c) * hNr
  have h2' : ∑ x : X, 2 * (2 * c * (r : ℂ) * conj (ψ x)).re = 4 * Complex.normSq c := by
    rw [← Finset.mul_sum, ← Complex.re_sum]
    have : ∑ x : X, 2 * c * (r : ℂ) * conj (ψ x) = 2 * c * conj c := by
      rw [hcc, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_; ring
    rw [this, show 2 * c * conj c = 2 * (c * conj c) by ring, Complex.mul_conj]
    simp [Complex.normSq_ofReal]; ring
  rw [h1', h2']; ring

lemma nsq_G (hN : 0 < Fintype.card X) (S : Finset X) (ψ : X → ℂ) : nsq (G S ψ) = nsq ψ := by
  unfold G; rw [nsq_diffuse hN, nsq_oracle]

lemma nsq_iter (hN : 0 < Fintype.card X) (S : Finset X) (ψ : X → ℂ) (m : ℕ) :
    nsq ((G S)^[m] ψ) = nsq ψ := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply', nsq_G hN, ih]

end unitary

section gates

/-- The two gate types: one oracle call, one diffusion. -/
inductive Gate
  | oracle
  | diffusion

/-- Action of a gate. -/
noncomputable def runGate (S : Finset X) : Gate → (X → ℂ) → (X → ℂ)
  | Gate.oracle => oracleRefl S
  | Gate.diffusion => diffuse

/-- Action of a gate list, first gate first. -/
noncomputable def run (S : Finset X) : List Gate → (X → ℂ) → (X → ℂ)
  | [], ψ => ψ
  | g :: l, ψ => run S l (runGate S g ψ)

/-- Number of oracle calls. -/
def calls : List Gate → ℕ
  | [] => 0
  | Gate.oracle :: l => calls l + 1
  | Gate.diffusion :: l => calls l

/-- Number of diffusion gates. -/
def diffs : List Gate → ℕ
  | [] => 0
  | Gate.oracle :: l => diffs l
  | Gate.diffusion :: l => diffs l + 1

/-- Total cost when one diffusion costs `cD` gates and one oracle call costs one unit. -/
def cost (cD : ℕ) (l : List Gate) : ℕ := calls l + cD * diffs l

/-- The gate list of `m` Grover iterations. -/
def circ : ℕ → List Gate
  | 0 => []
  | m + 1 => circ m ++ [Gate.oracle, Gate.diffusion]

lemma run_append (S : Finset X) (l₁ l₂ : List Gate) (ψ : X → ℂ) :
    run S (l₁ ++ l₂) ψ = run S l₂ (run S l₁ ψ) := by
  induction l₁ generalizing ψ with
  | nil => rfl
  | cons g l ih => simp [run, ih]

lemma calls_append (l₁ l₂ : List Gate) : calls (l₁ ++ l₂) = calls l₁ + calls l₂ := by
  induction l₁ with
  | nil => simp [calls]
  | cons g l ih => cases g <;> simp [calls, ih] <;> omega

lemma diffs_append (l₁ l₂ : List Gate) : diffs (l₁ ++ l₂) = diffs l₁ + diffs l₂ := by
  induction l₁ with
  | nil => simp [diffs]
  | cons g l ih => cases g <;> simp [diffs, ih] <;> omega

/-- The gate list `circ m` realises `G^m`. -/
theorem run_circ (S : Finset X) (m : ℕ) (ψ : X → ℂ) : run S (circ m) ψ = (G S)^[m] ψ := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [circ, run_append, ih, Function.iterate_succ_apply']
    simp [run, runGate, G]

/-- Each Grover iteration costs one oracle call: `calls (G^m) = m`. -/
theorem calls_circ (m : ℕ) : calls (circ m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [circ, calls_append, ih]; simp [calls]

theorem diffs_circ (m : ℕ) : diffs (circ m) = m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [circ, diffs_append, ih]; simp [diffs]

theorem cost_circ (cD m : ℕ) : cost cD (circ m) = m + cD * m := by
  simp [cost, calls_circ, diffs_circ]

end gates

/-! ### Non-vacuity -/

section nonvac

/-- The marked set `{0}` in `Fin N`. -/
def one0 (N : ℕ) [NeZero N] : Finset (Fin N) := {0}

lemma theta_four : theta (one0 4) = Real.pi / 6 := by
  unfold theta one0
  simp only [Finset.card_singleton, Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
  have : Real.sqrt ((1 : ℝ) / 4) = Real.sin (Real.pi / 6) := by
    rw [Real.sin_pi_div_six, Real.sqrt_eq_iff_mul_self_eq] <;> norm_num
  rw [this]
  exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])

/-- `N = 4`, `t = 1`: one iteration gives exactly the marked state. -/
theorem nonvac_four : (G (one0 4)) (unif (Fin 4)) = goodUnif (one0 4) := by
  have h1 : 1 ≤ (one0 4).card := by simp [one0]
  have := grover_pow h1 1
  simp only [Function.iterate_one] at this
  rw [this, theta_four]
  unfold vec
  funext x
  have e1 : Real.sin ((2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6)) = 1 := by
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 by push_cast; ring]
    exact Real.sin_pi_div_two
  have e2 : Real.cos ((2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6)) = 0 := by
    rw [show (2 * ((1 : ℕ) : ℝ) + 1) * (Real.pi / 6) = Real.pi / 2 by push_cast; ring]
    exact Real.cos_pi_div_two
  rw [e1, e2]; simp

/-- Failing case: with `m = 0` and `N = 4`, `t = 1` the success probability is `1/4`, not `1`. -/
theorem fail_zero_four :
    succProb (one0 4) ((G (one0 4))^[0] (unif (Fin 4))) = 1 / 4 ∧
      succProb (one0 4) ((G (one0 4))^[0] (unif (Fin 4))) ≠ 1 := by
  have h1 : 1 ≤ (one0 4).card := by simp [one0]
  have : succProb (one0 4) ((G (one0 4))^[0] (unif (Fin 4))) = 1 / 4 := by
    rw [succProb_pow h1, theta_four]
    simp [Real.sin_pi_div_six]; norm_num
  rw [this]; constructor <;> norm_num

/-- `N = 8`, `t = 1`, `m = 2`: success probability is `121 / 128`. -/
theorem nonvac_eight :
    succProb (one0 8) ((G (one0 8))^[2] (unif (Fin 8))) = 121 / 128 := by
  have h1 : 1 ≤ (one0 8).card := by simp [one0]
  rw [succProb_pow h1]
  have hs : Real.sin (theta (one0 8)) ^ 2 = 1 / 8 := by
    rw [sin_theta h1, Real.sq_sqrt (by positivity)]; simp [one0]
  set θ := theta (one0 8)
  have hc : Real.cos θ ^ 2 = 7 / 8 := by nlinarith [Real.sin_sq_add_cos_sq θ]
  have : (2 * ((2 : ℕ) : ℝ) + 1) * θ = 3 * θ + 2 * θ := by push_cast; ring
  rw [this, Real.sin_add]
  have h3 : Real.sin (3 * θ) = 5 * Real.sin θ / 2 := by
    rw [Real.sin_three_mul]; linear_combination (-4 * Real.sin θ) * hs
  have h3c : Real.cos (3 * θ) = Real.cos θ / 2 := by
    rw [Real.cos_three_mul]; linear_combination (4 * Real.cos θ) * hc
  have h2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have h2c : Real.cos (2 * θ) = 3 / 4 := by
    rw [Real.cos_two_mul']; linear_combination hc - hs
  have h5 : Real.sin (3 * θ) * Real.cos (2 * θ) + Real.cos (3 * θ) * Real.sin (2 * θ) =
      11 * Real.sin θ / 4 := by
    rw [h3, h3c, h2, h2c]; linear_combination Real.sin θ * hc
  rw [h5]; linear_combination (121 / 16) * hs

end nonvac

end U02W4
