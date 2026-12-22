import Mathlib
import U03W1_Refl

/-!
# The amplitude amplification iterate

For a circuit `A` with initial state `ψ0 = A |0>`, a flag qubit `fl`, and `a` the squared norm of the part of
`ψ0` with flag equal to one, the iterate
`sign flip on the flag, A^{-1}, reflection about zero, A`
acts on the plane spanned by the flagged and the unflagged part of `ψ0` as a rotation (up to the sign
`-1` per step). After `k` steps the squared norm of the flagged part is `sin ((2 k + 1) θ) ^ 2` with
`sin θ = sqrt a`.
-/

namespace U03W1
open Targets
open scoped Classical

variable {n m l : ℕ}

/-- A circuit on `n` qubits moved to the first `n` of `n + k` qubits. -/
def liftC (k : ℕ) (C : Circ n m l) : Circ (n + k) m l := C.map (Instr.lift k)

theorem run_liftC (O : Bits m → Bits l) (k : ℕ) (C : Circ n m l) (ψ : Bits n → ℂ) :
    run O (liftC k C) (extZ k ψ) = extZ k (run O C ψ) := by
  induction C generalizing ψ with
  | nil => rfl
  | cons i C ih =>
    simp only [liftC, List.map_cons] at ih ⊢
    rw [run_cons, run_cons, Instr.apply_lift, ih]

theorem queries_liftC (k : ℕ) (C : Circ n m l) : queries (liftC k C) = queries C := by
  unfold queries liftC
  rw [List.countP_map]
  congr 1
  funext i
  simp [Function.comp, Instr.lift_isQuery]

theorem length_liftC (k : ℕ) (C : Circ n m l) : (liftC k C).length = C.length := by
  simp [liftC]

theorem wf_liftC (k : ℕ) (C : Circ n m l) (hC : ∀ i ∈ C, i.WF) : ∀ i ∈ liftC k C, i.WF := by
  intro i hi
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
  exact Instr.lift_wf k j (hC j hj)

/-- The Grover iterate on `n + n` qubits: sign flip on the flag, the inverse of `A`, the reflection about
zero with clean ancillas, and `A`. As a list it is run from left to right. -/
def iter (A : Circ n m l) (fl : Fin n) : Circ (n + n) m l :=
  signGate (Fin.castAdd n fl) ++ liftC n (invCirc A) ++ zeroRefl n m l ++ liftC n A

/-- `k` repetitions of the iterate. -/
def iterPow (A : Circ n m l) (fl : Fin n) (k : ℕ) : Circ (n + n) m l :=
  (List.replicate k (iter A fl)).flatten

/-- Sign flip on the flagged states. -/
def Sg (fl : Fin n) (φ : Bits n → ℂ) : Bits n → ℂ := fun b => if b fl then -φ b else φ b

/-- Sign flip on the zero state. -/
def S0 (φ : Bits n → ℂ) : Bits n → ℂ := fun b => if b = (fun _ => false) then -φ b else φ b

/-- The iterate as a map of amplitude vectors on `n` qubits. -/
noncomputable def Gop (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (φ : Bits n → ℂ) : Bits n → ℂ :=
  run O A (S0 (run O (invCirc A) (Sg fl φ)))

theorem signGate_lift (fl : Fin n) : (signGate (Fin.castAdd n fl) : Circ (n + n) m l) =
    liftC n (signGate fl) := rfl

theorem run_iter (hn : 1 ≤ n) (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (φ : Bits n → ℂ) :
    run O (iter A fl) (extZ n φ) = extZ n (Gop O A fl φ) := by
  unfold iter
  rw [run_append_circ, run_append_circ, run_append_circ, signGate_lift, run_liftC]
  have h1 : run O (signGate fl) φ = Sg fl φ := by
    funext b; rw [run_signGate]; rfl
  rw [h1, run_liftC, run_zeroRefl hn, run_liftC]
  rfl

theorem iterPow_succ (A : Circ n m l) (fl : Fin n) (k : ℕ) :
    iterPow A fl (k + 1) = iter A fl ++ iterPow A fl k := by
  simp [iterPow, List.replicate_succ]

theorem run_iterPow (hn : 1 ≤ n) (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (k : ℕ)
    (φ : Bits n → ℂ) : run O (iterPow A fl k) (extZ n φ) = extZ n ((Gop O A fl)^[k] φ) := by
  induction k generalizing φ with
  | zero => simp [iterPow, run]
  | succ k ih =>
    rw [iterPow_succ, run_append_circ, run_iter hn, ih, Function.iterate_succ_apply]

/-! ### Counts -/

theorem queries_iter (A : Circ n m l) (fl : Fin n) : queries (iter A fl) = 2 * queries A := by
  unfold iter
  simp only [queries_append, queries_liftC, queries_invCirc, queries_zeroRefl]
  have : queries (signGate (Fin.castAdd n fl) : Circ (n + n) m l) = 0 := by
    simp [queries, signGate, Instr.isQuery]
  omega

theorem length_iter (A : Circ n m l) (fl : Fin n) : (iter A fl).length ≤ 14 * A.length + 4 * n + 30 := by
  unfold iter
  simp only [List.length_append, length_liftC]
  have h1 := length_invCirc A
  have h2 := length_zeroRefl n m l
  have h3 : (signGate (Fin.castAdd n fl) : Circ (n + n) m l).length = 4 := rfl
  omega

theorem wf_iter (A : Circ n m l) (fl : Fin n) (hA : ∀ i ∈ A, i.WF) : ∀ i ∈ iter A fl, i.WF := by
  intro i hi
  unfold iter at hi
  simp only [List.mem_append] at hi
  rcases hi with ((h | h) | h) | h
  · simp [signGate] at h; subst h; trivial
  · exact wf_liftC n _ (wf_invCirc A hA) i h
  · exact wf_zeroRefl n m l i h
  · exact wf_liftC n A hA i h

theorem queries_iterPow (A : Circ n m l) (fl : Fin n) (k : ℕ) :
    queries (iterPow A fl k) = k * (2 * queries A) := by
  induction k with
  | zero => simp [iterPow, queries]
  | succ k ih => rw [iterPow_succ, queries_append, ih, queries_iter]; ring

theorem length_iterPow (A : Circ n m l) (fl : Fin n) (k : ℕ) :
    (iterPow A fl k).length ≤ k * (14 * A.length + 4 * n + 30) := by
  induction k with
  | zero => simp [iterPow]
  | succ k ih =>
    rw [iterPow_succ, List.length_append]
    have := length_iter A fl
    nlinarith


/-! ### The plane spanned by the flagged and the unflagged part -/

/-- The state after running `A` on the zero state. -/
noncomputable def psi0 (O : Bits m → Bits l) (A : Circ n m l) : Bits n → ℂ :=
  run O A (basis (fun _ => false))

/-- Squared norm of the flagged part. -/
noncomputable def flagMass (fl : Fin n) (ψ : Bits n → ℂ) : ℝ := ∑ b, if b fl then ‖ψ b‖ ^ 2 else 0

/-- Squared norm of the unflagged part. -/
noncomputable def freeMass (fl : Fin n) (ψ : Bits n → ℂ) : ℝ := ∑ b, if b fl then 0 else ‖ψ b‖ ^ 2

/-- The flagged part. -/
def Pp (fl : Fin n) (ψ : Bits n → ℂ) : Bits n → ℂ := fun b => if b fl then ψ b else 0

/-- The unflagged part. -/
def Qp (fl : Fin n) (ψ : Bits n → ℂ) : Bits n → ℂ := fun b => if b fl then 0 else ψ b

/-- Success amplitude: the squared norm of the flagged part of `A |0>`. -/
noncomputable def amp (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) : ℝ := flagMass fl (psi0 O A)

/-- The rotation angle. -/
noncomputable def theta (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) : ℝ :=
  Real.arcsin (Real.sqrt (amp O A fl))

/-- The state after `k` iterates, on `n` qubits. -/
noncomputable def psiM (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n) (k : ℕ) : Bits n → ℂ :=
  (Gop O A fl)^[k] (psi0 O A)

variable (O : Bits m → Bits l) (A : Circ n m l) (fl : Fin n)

theorem normSq_psi0 (hA : ∀ i ∈ A, i.WF) : normSq (psi0 O A) = 1 := by
  unfold psi0
  rw [normSq_run O A hA]
  unfold normSq basis
  have : ∀ b : Bits n, ‖(if b = (fun _ => false) then (1 : ℂ) else 0)‖ ^ 2 =
      if b = (fun _ => false) then 1 else 0 := by
    intro b; split_ifs <;> simp
  simp_rw [this]
  simp

theorem mass_add (hA : ∀ i ∈ A, i.WF) : flagMass fl (psi0 O A) + freeMass fl (psi0 O A) = 1 := by
  rw [← normSq_psi0 O A hA]
  unfold flagMass freeMass normSq
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> simp

theorem flagMass_nonneg (ψ : Bits n → ℂ) : 0 ≤ flagMass fl ψ :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> positivity

theorem freeMass_nonneg (ψ : Bits n → ℂ) : 0 ≤ freeMass fl ψ :=
  Finset.sum_nonneg fun b _ => by split_ifs <;> positivity

theorem amp_le_one (hA : ∀ i ∈ A, i.WF) : amp O A fl ≤ 1 := by
  have := mass_add O A fl hA
  have := freeMass_nonneg fl (psi0 O A)
  unfold amp; linarith

theorem amp_nonneg : 0 ≤ amp O A fl := flagMass_nonneg fl _

theorem psi0_split : psi0 O A = Pp fl (psi0 O A) + Qp fl (psi0 O A) := by
  funext b; by_cases h : b fl <;> simp [Pp, Qp, h]

theorem Sg_span (x y : ℂ) (ψ : Bits n → ℂ) :
    Sg fl (x • Pp fl ψ + y • Qp fl ψ) = (-x) • Pp fl ψ + y • Qp fl ψ := by
  funext b; by_cases h : b fl <;> simp [Sg, Pp, Qp, h]

/-- Inner product of `psi0` against a vector of the plane. -/
theorem ip_psi0_span (x y : ℂ) :
    ip (psi0 O A) (x • Pp fl (psi0 O A) + y • Qp fl (psi0 O A)) =
      x * (flagMass fl (psi0 O A) : ℂ) + y * (freeMass fl (psi0 O A) : ℂ) := by
  unfold ip flagMass freeMass
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h2 : (starRingEnd ℂ) (psi0 O A b) * psi0 O A b = ((‖psi0 O A b‖ : ℝ) : ℂ) ^ 2 := by
    rw [Complex.conj_mul']
  by_cases h : b fl
  · simp [Pp, Qp, h]
    rw [mul_left_comm, h2]
  · simp [Pp, Qp, h]
    rw [mul_left_comm, h2]

theorem inv_zero_coeff (hA : ∀ i ∈ A, i.WF) (φ : Bits n → ℂ) :
    run O (invCirc A) φ (fun _ => false) = ip (psi0 O A) φ := by
  have h1 : φ = run O A (run O (invCirc A) φ) := (run_circ_invCirc O A hA φ).symm
  conv_rhs => rw [h1]
  unfold psi0
  rw [ip_run O A hA]
  unfold ip basis
  simp

theorem UsU (hA : ∀ i ∈ A, i.WF) (φ : Bits n → ℂ) :
    run O A (S0 (run O (invCirc A) φ)) = φ - (2 * ip (psi0 O A) φ) • psi0 O A := by
  set χ := run O (invCirc A) φ with hχ
  have hS : S0 χ = χ - (2 * χ (fun _ => false)) • basis (fun _ => false) := by
    funext b
    by_cases hb : b = fun _ => false
    · subst hb; simp [S0, basis]; ring
    · simp [S0, basis, hb]
  rw [hS, run_sub, run_smul, hχ, run_circ_invCirc O A hA φ, inv_zero_coeff O A hA φ]
  rfl

theorem Gop_eq (hA : ∀ i ∈ A, i.WF) (φ : Bits n → ℂ) :
    Gop O A fl φ = Sg fl φ - (2 * ip (psi0 O A) (Sg fl φ)) • psi0 O A := by
  unfold Gop
  exact UsU O A hA (Sg fl φ)

/-- One step of the coefficients in the plane. -/
def stepc (a : ℝ) (p : ℂ × ℂ) : ℂ × ℂ :=
  (-p.1 + 2 * (p.1 * a - p.2 * (1 - a)), p.2 + 2 * (p.1 * a - p.2 * (1 - a)))

theorem Gop_span (hA : ∀ i ∈ A, i.WF) (x y : ℂ) :
    Gop O A fl (x • Pp fl (psi0 O A) + y • Qp fl (psi0 O A)) =
      (stepc (amp O A fl) (x, y)).1 • Pp fl (psi0 O A) + (stepc (amp O A fl) (x, y)).2 • Qp fl (psi0 O A) := by
  rw [Gop_eq O A fl hA, Sg_span, ip_psi0_span]
  have hm : freeMass fl (psi0 O A) = 1 - amp O A fl := by
    have := mass_add O A fl hA; unfold amp; linarith
  rw [hm, show flagMass fl (psi0 O A) = amp O A fl from rfl]
  funext b
  by_cases h : b fl
  · simp [stepc, Pp, Qp, h]; push_cast; ring
  · simp [stepc, Pp, Qp, h]; push_cast; ring

/-- Coefficients of the state after `k` iterates in the plane. -/
def cf (a : ℝ) : ℕ → ℂ × ℂ
  | 0 => (1, 1)
  | k + 1 => stepc a (cf a k)

theorem psiM_cf (hA : ∀ i ∈ A, i.WF) (k : ℕ) :
    psiM O A fl k = (cf (amp O A fl) k).1 • Pp fl (psi0 O A) + (cf (amp O A fl) k).2 • Qp fl (psi0 O A) := by
  induction k with
  | zero =>
    simp only [psiM, Function.iterate_zero, id, cf, one_smul]
    exact psi0_split O A fl
  | succ k ih =>
    have : psiM O A fl (k + 1) = Gop O A fl (psiM O A fl k) := by
      simp only [psiM, Function.iterate_succ_apply']
    rw [this, ih, Gop_span O A fl hA]
    rfl


theorem step_alg (s c S C ε : ℝ) (hs : 0 < s) (hc : 0 < c) (hsc : s ^ 2 + c ^ 2 = 1) :
    (-(ε * S / s) + 2 * ((ε * S / s) * s ^ 2 - (ε * C / c) * c ^ 2) =
      (-ε) * (S * (c ^ 2 - s ^ 2) + C * (2 * s * c)) / s) ∧
    ((ε * C / c) + 2 * ((ε * S / s) * s ^ 2 - (ε * C / c) * c ^ 2) =
      (-ε) * (C * (c ^ 2 - s ^ 2) - S * (2 * s * c)) / c) := by
  constructor
  · field_simp
    linear_combination (ε * S) * hsc
  · field_simp
    linear_combination (-(ε * C)) * hsc

theorem step_alg2 (a s c S C ε : ℝ) (hs : 0 < s) (hc : 0 < c) (hs2 : s ^ 2 = a) (hc2 : c ^ 2 = 1 - a) :
    (-(ε * S / s) + 2 * ((ε * S / s) * a - (ε * C / c) * (1 - a)) =
      (-ε) * (S * (c ^ 2 - s ^ 2) + C * (2 * s * c)) / s) ∧
    ((ε * C / c) + 2 * ((ε * S / s) * a - (ε * C / c) * (1 - a)) =
      (-ε) * (C * (c ^ 2 - s ^ 2) - S * (2 * s * c)) / c) := by
  subst hs2
  have hsc : s ^ 2 + c ^ 2 = 1 := by linarith
  rw [← hc2]
  exact step_alg s c S C ε hs hc hsc

theorem stepc_real (a X Y : ℝ) : stepc a ((X : ℂ), (Y : ℂ)) =
    (((-X + 2 * (X * a - Y * (1 - a)) : ℝ) : ℂ), ((Y + 2 * (X * a - Y * (1 - a)) : ℝ) : ℂ)) := by
  refine Prod.ext ?_ ?_ <;> simp [stepc]

/-- Closed form of the coefficients when `0 < a < 1`. -/
theorem cf_closed (a : ℝ) (h0 : 0 < a) (h1 : a < 1) (k : ℕ) :
    cf a k = (((((-1 : ℝ) ^ k * Real.sin ((2 * k + 1) * Real.arcsin (Real.sqrt a)) / Real.sqrt a : ℝ)) : ℂ),
      ((((-1 : ℝ) ^ k * Real.cos ((2 * k + 1) * Real.arcsin (Real.sqrt a)) / Real.sqrt (1 - a) : ℝ)) : ℂ)) := by
  have hs : 0 < Real.sqrt a := Real.sqrt_pos.mpr h0
  have hc : 0 < Real.sqrt (1 - a) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt h0.le
  have hc2 : Real.sqrt (1 - a) ^ 2 = 1 - a := Real.sq_sqrt (by linarith)
  have hsc : Real.sqrt a ^ 2 + Real.sqrt (1 - a) ^ 2 = 1 := by rw [hs2, hc2]; ring
  set θ := Real.arcsin (Real.sqrt a) with hθ
  have hsin : Real.sin θ = Real.sqrt a :=
    Real.sin_arcsin (by linarith) (by nlinarith)
  have hcos : Real.cos θ = Real.sqrt (1 - a) := by
    rw [hθ, Real.cos_arcsin, hs2]
  induction k with
  | zero =>
    simp only [cf, Nat.cast_zero, mul_zero, zero_add, one_mul, pow_zero]
    rw [hsin, hcos]
    ext <;> simp [div_self hs.ne', div_self hc.ne']
  | succ k ih =>
    have hS : Real.sin ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.sin ((2 * k + 1) * θ) * (Real.sqrt (1 - a) ^ 2 - Real.sqrt a ^ 2) +
        Real.cos ((2 * k + 1) * θ) * (2 * Real.sqrt a * Real.sqrt (1 - a)) := by
      rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 1) * θ + 2 * θ by push_cast; ring, Real.sin_add,
        Real.sin_two_mul, Real.cos_two_mul, hsin, hcos]
      rw [hs2, hc2]; ring_nf
    have hC : Real.cos ((2 * ((k + 1 : ℕ) : ℝ) + 1) * θ) =
        Real.cos ((2 * k + 1) * θ) * (Real.sqrt (1 - a) ^ 2 - Real.sqrt a ^ 2) -
        Real.sin ((2 * k + 1) * θ) * (2 * Real.sqrt a * Real.sqrt (1 - a)) := by
      rw [show (2 * ((k + 1 : ℕ) : ℝ) + 1) * θ = (2 * k + 1) * θ + 2 * θ by push_cast; ring, Real.cos_add,
        Real.sin_two_mul, Real.cos_two_mul, hsin, hcos]
      rw [hs2, hc2]; ring_nf
    obtain ⟨e1, e2⟩ := step_alg2 a (Real.sqrt a) (Real.sqrt (1 - a)) (Real.sin ((2 * k + 1) * θ))
      (Real.cos ((2 * k + 1) * θ)) ((-1 : ℝ) ^ k) hs hc hs2 hc2
    have hcf : cf a (k + 1) = stepc a (cf a k) := rfl
    rw [hcf, ih, stepc_real]
    refine Prod.ext ?_ ?_
    · simp only
      congr 1
      rw [e1, hS, pow_succ]; ring
    · simp only
      congr 1
      rw [e2, hC, pow_succ]; ring


theorem cf_snd_zero (k : ℕ) : (cf 0 k).2 = (-1) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (stepc 0 (cf 0 k)).2 = _
    simp only [stepc, ih]; push_cast; ring

theorem cf_fst_one (k : ℕ) : (cf 1 k).1 = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    show (stepc 1 (cf 1 k)).1 = _
    simp only [stepc, ih]; push_cast; ring

theorem flagMass_span (x y : ℂ) (ψ : Bits n → ℂ) :
    flagMass fl (x • Pp fl ψ + y • Qp fl ψ) = ‖x‖ ^ 2 * flagMass fl ψ := by
  unfold flagMass
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b fl <;> simp [Pp, Qp, h, norm_mul, mul_pow]

theorem flagged_zero (ψ : Bits n → ℂ) (h : flagMass fl ψ = 0) : Pp fl ψ = 0 := by
  funext b
  by_cases hb : b fl
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by split_ifs <;> positivity)).mp h b
      (Finset.mem_univ b)
    simp only [hb, ite_true] at this
    simp [Pp, hb, pow_eq_zero_iff] at this ⊢
    exact this
  · simp [Pp, hb]

theorem free_zero (ψ : Bits n → ℂ) (h : freeMass fl ψ = 0) : Qp fl ψ = 0 := by
  funext b
  by_cases hb : b fl
  · simp [Qp, hb]
  · have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => by split_ifs <;> positivity)).mp h b
      (Finset.mem_univ b)
    simp only [hb] at this
    simp [Qp, hb, pow_eq_zero_iff] at this ⊢
    exact this

/-- The normalised flagged part of `A |0>`. -/
noncomputable def gvec : Bits n → ℂ :=
  fun b => Pp fl (psi0 O A) b / ((Real.sqrt (amp O A fl) : ℝ) : ℂ)

/-- The normalised unflagged part of `A |0>`. -/
noncomputable def bvec : Bits n → ℂ :=
  fun b => Qp fl (psi0 O A) b / ((Real.sqrt (1 - amp O A fl) : ℝ) : ℂ)

/-- The state after `k` iterates in the generic case `0 < a < 1`. -/
theorem psiM_generic (hA : ∀ i ∈ A, i.WF) (h0 : 0 < amp O A fl) (h1 : amp O A fl < 1) (k : ℕ) :
    psiM O A fl k = ((-1 : ℂ) ^ k) • (((Real.sin ((2 * k + 1) * theta O A fl) : ℝ) : ℂ) • gvec O A fl +
      ((Real.cos ((2 * k + 1) * theta O A fl) : ℝ) : ℂ) • bvec O A fl) := by
  rw [psiM_cf O A fl hA, cf_closed _ h0 h1]
  funext b
  simp only [gvec, bvec, theta, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  push_cast
  ring

theorem psiM_zero (hA : ∀ i ∈ A, i.WF) (h : amp O A fl = 0) (k : ℕ) :
    psiM O A fl k = ((-1 : ℂ) ^ k) • psi0 O A := by
  have hP : Pp fl (psi0 O A) = 0 := flagged_zero fl _ h
  rw [psiM_cf O A fl hA, hP, h, cf_snd_zero]
  have := psi0_split O A fl
  rw [hP] at this
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, zero_add]
  have hb := congrFun this b
  simp only [Pi.add_apply, Pi.zero_apply, zero_add] at hb
  rw [← hb]

theorem psiM_one (hA : ∀ i ∈ A, i.WF) (h : amp O A fl = 1) (k : ℕ) :
    psiM O A fl k = psi0 O A := by
  have hm := mass_add O A fl hA
  have hfree : freeMass fl (psi0 O A) = 0 := by unfold amp at h; linarith
  have hQ : Qp fl (psi0 O A) = 0 := free_zero fl _ hfree
  rw [psiM_cf O A fl hA, hQ, h, cf_fst_one]
  have := psi0_split O A fl
  rw [hQ] at this
  funext b
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, add_zero, one_mul]
  have hb := congrFun this b
  simp only [Pi.add_apply, Pi.zero_apply, add_zero] at hb
  rw [← hb]

/-- The squared norm of the flagged part after `k` iterates. -/
theorem flagMass_psiM (hA : ∀ i ∈ A, i.WF) (k : ℕ) :
    flagMass fl (psiM O A fl k) = Real.sin ((2 * k + 1) * theta O A fl) ^ 2 := by
  have h0 := amp_nonneg O A fl
  have h1 := amp_le_one O A fl hA
  rcases h0.eq_or_lt with h | h
  · -- a = 0
    rw [psiM_cf O A fl hA, flagMass_span]
    have : flagMass fl (psi0 O A) = 0 := h.symm
    rw [this]
    have : theta O A fl = 0 := by
      unfold theta; rw [← h]; simp
    rw [this]; simp
  · rcases h1.eq_or_lt with h' | h'
    · -- a = 1
      rw [psiM_one O A fl hA h' k]
      have : theta O A fl = Real.pi / 2 := by
        unfold theta; rw [h']; simp
      rw [this]
      have e : (2 * (k : ℝ) + 1) * (Real.pi / 2) = Real.pi / 2 + k * Real.pi := by ring
      rw [e, Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_nat_mul_pi]
      have : flagMass fl (psi0 O A) = 1 := h'
      rw [this]
      have : Real.cos (k * Real.pi) ^ 2 = 1 := by
        rw [Real.cos_sq', Real.sin_nat_mul_pi]; ring
      nlinarith [this]
    · rw [psiM_cf O A fl hA, flagMass_span, cf_closed _ h h']
      have hs : 0 < Real.sqrt (amp O A fl) := Real.sqrt_pos.mpr h
      have hs2 : Real.sqrt (amp O A fl) ^ 2 = amp O A fl := Real.sq_sqrt h.le
      simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs]
      have : flagMass fl (psi0 O A) = amp O A fl := rfl
      have e : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
      rw [this, theta, div_pow, mul_pow, e, hs2]
      field_simp

end U03W1
