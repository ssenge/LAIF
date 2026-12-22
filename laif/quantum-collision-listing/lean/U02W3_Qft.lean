import U02W3_Gates

/-!
# The inverse quantum Fourier transform circuit

The circuit `invQft i` reverses the order of the counter qubits by swaps and then, for each qubit
in turn, applies a Hadamard followed by controlled phases `exp(-pi I / 2^d)` to the later qubits.
It computes the matrix with entries `2^(-i/2) exp(-2 pi I j c / 2^i)` (little-endian numbers).
-/

namespace U02W3

open Complex
open scoped Classical

variable {i : ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

/-! ### The sign phase -/

/-- `exp(-pi I x)`. -/
noncomputable def ph (x : ℝ) : ℂ := Complex.exp (-(Real.pi : ℂ) * Complex.I * (x : ℂ))

lemma ph_add (x y : ℝ) : ph (x + y) = ph x * ph y := by
  unfold ph; rw [← Complex.exp_add]; congr 1; push_cast; ring

lemma ph_zero : ph 0 = 1 := by simp [ph]

lemma ph_one : ph 1 = -1 := by
  unfold ph
  have : -(Real.pi : ℂ) * Complex.I * ((1 : ℝ) : ℂ) = -((Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  rw [this, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

lemma ph_two_nat (n : ℕ) : ph (2 * n) = 1 := by
  unfold ph
  have : -(Real.pi : ℂ) * Complex.I * ((2 * (n : ℝ) : ℝ) : ℂ) = -((n : ℂ) * (2 * Real.pi * Complex.I)) := by
    push_cast; ring
  rw [this, Complex.exp_neg]
  have h := Complex.exp_nat_mul_two_pi_mul_I n
  rw [show (n : ℂ) * (2 * Real.pi * Complex.I) = n * (2 * Real.pi * Complex.I) from rfl, h]; simp

lemma hsign_eq (a b : Bool) : hsign a b = ph ((if a then 1 else 0) * (if b then 1 else 0)) := by
  cases a <;> cases b <;> simp [hsign, ph_zero, ph_one]

lemma rt_mul_rt : rt * rt = 1 / 2 := by
  unfold rt
  rw [← Complex.ofReal_mul]
  have : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [this]; simp

/-! ### Bits -/

lemma bn_fin (c : Fin i → Bool) (t : Fin i) : bn c t.val = if c t then 1 else 0 := by
  simp [bn, t.2]

lemma bn_ge (c : Fin i → Bool) {n : ℕ} (h : i ≤ n) : bn c n = 0 := by
  simp [bn, not_lt.mpr h]

lemma bn_update (c : Fin i → Bool) (u : Fin i) (b : Bool) {p : ℕ} (hp : p ≠ u.val) :
    bn (Function.update c u b) p = bn c p := by
  unfold bn
  by_cases h : p < i
  · have this : (⟨p, h⟩ : Fin i) ≠ u := fun e => hp (by simpa using congrArg Fin.val e)
    have e : Function.update c u b ⟨p, h⟩ = c ⟨p, h⟩ := Function.update_of_ne this _ _
    simp [h, e]
  · simp [h]

/-! ### Reversal of the counter by swaps -/

/-- The partial reversal: positions below `k` and above `i-1-k` are exchanged. -/
def rho (i k : ℕ) (q : Fin i) : Fin i :=
  if q.val < k ∨ i - 1 - q.val < k then Fin.rev q else q

lemma run_swapLayer (V : Matrix σ σ ℂ) (ψ : St i σ) (k : ℕ) (hk : 2 * k ≤ i) :
    run V (swapLayer i k) ψ = fun cs => ψ (cs.1 ∘ rho i k, cs.2) := by
  induction k with
  | zero => funext cs; simp [swapLayer, run_nil, rho]; rfl
  | succ k ih =>
    have hk' : k < i := by omega
    have := ih (by omega)
    unfold swapLayer
    rw [dif_pos hk', run_append, this, run_single]
    funext cs
    simp only [stepFn]
    congr 2
    funext q
    simp only [Function.comp]
    congr 1
    apply congrArg
    apply Fin.ext
    simp only [rho, Equiv.swap_apply_def, Fin.ext_iff, Fin.val_rev]
    split_ifs <;> simp_all <;> omega

lemma rho_half (i : ℕ) : rho i (i / 2) = Fin.rev := by
  funext q
  simp only [rho]
  split_ifs with h
  · rfl
  · apply Fin.ext; simp only [Fin.val_rev]; omega

lemma run_swapLayer_rev (V : Matrix σ σ ℂ) (ψ : St i σ) :
    run V (swapLayer i (i / 2)) ψ = fun cs => ψ (cs.1 ∘ Fin.rev, cs.2) := by
  rw [run_swapLayer V ψ _ (by omega), rho_half]

/-! ### Invariants of the stages on a basis state -/

/-- The counter agrees with `y` on all qubits from `u` on. -/
def Supp (y c : Fin i → Bool) (u : ℕ) : Prop := ∀ q : Fin i, u ≤ q.val → c q = y q

/-- The accumulated phase (in units of `pi`) of the stages below `u`. -/
noncomputable def Phi (y c : Fin i → Bool) (u : ℕ) : ℝ :=
  ∑ p ∈ Finset.range u,
    (bn c p * bn y p + ∑ k ∈ Finset.range i, bn c p * (bn y (p + 1 + k) / 2 ^ (k + 1)))

/-- The state after the stages below `u`, started in the basis state `y` of the counter and
`w` in the system. -/
noncomputable def Psi (y : Fin i → Bool) (w : σ → ℂ) (u : ℕ) : St i σ := fun cs =>
  (if Supp y cs.1 u then 1 else 0) * rt ^ u * ph (Phi y cs.1 u) * w cs.2

/-- The state in the middle of stage `u`, after `m` controlled phases. -/
noncomputable def Xi (y : Fin i → Bool) (w : σ → ℂ) (u m : ℕ) : St i σ := fun cs =>
  (if ∀ q : Fin i, u < q.val → cs.1 q = y q then 1 else 0) * rt ^ (u + 1) *
    ph (Phi y cs.1 u + bn cs.1 u * bn y u +
      bn cs.1 u * ∑ k ∈ Finset.range m, bn y (u + 1 + k) / 2 ^ (k + 1)) * w cs.2

lemma Phi_update (y c : Fin i → Bool) (u : Fin i) (b : Bool) :
    Phi y (Function.update c u b) u.val = Phi y c u.val := by
  unfold Phi
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p ≠ u.val := by have := Finset.mem_range.mp hp; omega
  simp only [bn_update c u b hp']

lemma supp_update (y c : Fin i → Bool) (u : Fin i) (b : Bool) :
    Supp y (Function.update c u b) u.val ↔
      (b = y u ∧ ∀ q : Fin i, u.val < q.val → c q = y q) := by
  constructor
  · intro h
    refine ⟨by simpa using h u le_rfl, fun q hq => ?_⟩
    have hne : q ≠ u := fun e => by subst e; omega
    simpa [Function.update_of_ne hne] using h q hq.le
  · rintro ⟨hb, hq⟩ q hq'
    by_cases e : q = u
    · subst e; simp [hb]
    · have : u.val < q.val := lt_of_le_of_ne hq' (fun h => e (Fin.ext h.symm))
      simp [Function.update_of_ne e, hq q this]

lemma step_H (V : Matrix σ σ ℂ) (y : Fin i → Bool) (w : σ → ℂ) (u : Fin i) :
    stepFn V (Instr.H u) (Psi y w u.val) = Xi y w u.val 0 := by
  funext ⟨c, s⟩
  simp only [stepFn, Xi, Psi, Fintype.sum_bool, supp_update, Phi_update]
  simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero, bn_fin]
  by_cases hS : ∀ q : Fin i, u < q → c q = y q
  · cases hc : c u <;> cases hy : y u <;>
      simp [hS, hsign, ph_add, ph_zero, ph_one, hc, hy, pow_succ] <;> (try simp only [if_pos hS]) <;> ring
  · cases hy : y u <;> simp [hS]

lemma cexp_phase (m : ℕ) :
    Complex.exp (((-Real.pi / 2 ^ (m + 1) : ℝ) : ℂ) * Complex.I) = ph (1 / 2 ^ (m + 1)) := by
  unfold ph; congr 1; push_cast; ring

lemma run_phaseLayer (V : Matrix σ σ ℂ) (y : Fin i → Bool) (w : σ → ℂ) (u : Fin i) (m : ℕ) :
    run V (phaseLayer i u m) (Xi y w u.val 0) = Xi y w u.val m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    unfold phaseLayer
    by_cases h : u.val + 1 + m < i
    · rw [dif_pos h, run_append, ih, run_single]
      funext ⟨c, s⟩
      simp only [stepFn, Xi]
      by_cases hS : ∀ q : Fin i, u.val < q.val → c q = y q
      · have hq := hS ⟨u.val + 1 + m, h⟩ (by show u.val < u.val + 1 + m; omega)
        have hby : bn y (u.val + 1 + m) = if y ⟨u.val + 1 + m, h⟩ then 1 else 0 :=
          bn_fin y ⟨u.val + 1 + m, h⟩
        have hexp : ∀ E : ℝ, ph (E + bn c u.val * (bn y (u.val + 1 + m) / 2 ^ (m + 1))) =
            ph E * (if c u && c ⟨u.val + 1 + m, h⟩ then ph (1 / 2 ^ (m + 1)) else 1) := by
          intro E
          rw [hby, ← hq, bn_fin c u]
          cases c u <;> cases c ⟨u.val + 1 + m, h⟩ <;> simp [ph_add, ph_zero]
        have hsum : ∀ E : ℝ, E + bn c u.val * bn y u.val + bn c u.val *
            ∑ k ∈ Finset.range (m + 1), bn y (u.val + 1 + k) / 2 ^ (k + 1) =
            (E + bn c u.val * bn y u.val + bn c u.val *
              ∑ k ∈ Finset.range m, bn y (u.val + 1 + k) / 2 ^ (k + 1)) +
              bn c u.val * (bn y (u.val + 1 + m) / 2 ^ (m + 1)) := by
          intro E; rw [Finset.sum_range_succ]; ring
        rw [hsum, hexp, if_pos hS, cexp_phase]
        by_cases hu : c u = true <;> by_cases hv : c ⟨u.val + 1 + m, h⟩ = true <;>
          simp [hu, hv] <;> ring
      · simp only [if_neg hS, mul_zero, zero_mul]
    · rw [dif_neg h, List.append_nil, ih]
      funext ⟨c, s⟩
      simp only [Xi]
      rw [Finset.sum_range_succ, bn_ge y (n := u.val + 1 + m) (by omega)]
      simp

lemma run_stage (V : Matrix σ σ ℂ) (y : Fin i → Bool) (w : σ → ℂ) (u : Fin i) :
    run V (stage i u) (Psi y w u.val) = Psi y w (u.val + 1) := by
  unfold stage
  rw [run_cons, step_H, run_phaseLayer]
  funext ⟨c, s⟩
  simp only [Xi, Psi, Phi]
  rw [Finset.sum_range_succ]
  have hS : (∀ q : Fin i, u.val < q.val → c q = y q) ↔ Supp y c (u.val + 1) := by
    unfold Supp; constructor <;> intro H q hq <;> exact H q (by omega)
  have hE : ∑ p ∈ Finset.range u.val,
        (bn c p * bn y p + ∑ k ∈ Finset.range i, bn c p * (bn y (p + 1 + k) / 2 ^ (k + 1))) +
      (bn c u.val * bn y u.val +
        ∑ k ∈ Finset.range i, bn c u.val * (bn y (u.val + 1 + k) / 2 ^ (k + 1))) =
      ∑ p ∈ Finset.range u.val,
        (bn c p * bn y p + ∑ k ∈ Finset.range i, bn c p * (bn y (p + 1 + k) / 2 ^ (k + 1))) +
        bn c u.val * bn y u.val + bn c u.val *
          ∑ k ∈ Finset.range i, bn y (u.val + 1 + k) / 2 ^ (k + 1) := by
    rw [Finset.mul_sum]
    ring
  rw [hE]
  simp only [hS, Phi]

lemma run_stages (V : Matrix σ σ ℂ) (y : Fin i → Bool) (w : σ → ℂ) (k : ℕ) (hk : k ≤ i) :
    run V (stages i k) (Psi y w 0) = Psi y w k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < i := hk
    unfold stages
    rw [dif_pos hk', run_append, ih (by omega)]
    exact run_stage V y w ⟨k, hk'⟩

lemma Psi_zero (y : Fin i → Bool) (w : σ → ℂ) :
    Psi y w 0 = fun cs => (if cs.1 = y then w cs.2 else 0) := by
  funext ⟨c, s⟩
  simp only [Psi, Phi, Finset.range_zero, Finset.sum_empty, ph_zero, pow_zero]
  by_cases h : c = y
  · subst h; simp [Supp]
  · have : ¬ Supp y c 0 := fun H => h (funext fun q => H q (Nat.zero_le _))
    rw [if_neg this, if_neg h]; simp

/-! ### The phase identity -/

lemma per_p (Y : ℕ → ℝ) (r p : ℕ) (hY : ∀ q, p + 1 + r ≤ q → Y q = 0) :
    ∑ q ∈ Finset.range (p + 1 + r), Y q * (2 ^ p * 2 ^ (p + 1 + r - 1 - q) * 2 / 2 ^ (p + 1 + r)) =
      Y p + ∑ k ∈ Finset.range (p + 1 + r), Y (p + 1 + k) / 2 ^ (k + 1) +
        2 * ∑ q ∈ Finset.range p, Y q * 2 ^ (p - q - 1) := by
  rw [Finset.sum_range_add, Finset.sum_range_succ]
  have hA : ∑ q ∈ Finset.range p,
      Y q * (2 ^ p * 2 ^ (p + 1 + r - 1 - q) * 2 / 2 ^ (p + 1 + r)) =
      2 * ∑ q ∈ Finset.range p, Y q * 2 ^ (p - q - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq' := Finset.mem_range.mp hq
    have e : (2:ℝ) ^ p * 2 ^ (p + 1 + r - 1 - q) * 2 = 2 ^ (p + 1 + r) * (2 * 2 ^ (p - q - 1)) := by
      have h1 : (2:ℝ) ^ p * 2 ^ (p + 1 + r - 1 - q) * 2 = 2 ^ (p + (p + 1 + r - 1 - q) + 1) := by
        rw [pow_succ, pow_add]
      have h2 : (2:ℝ) ^ (p + 1 + r) * (2 * 2 ^ (p - q - 1)) = 2 ^ ((p + 1 + r) + (p - q - 1) + 1) := by
        rw [pow_succ, pow_add]; ring
      rw [h1, h2]; congr 1; omega
    have hpos : (0:ℝ) < 2 ^ (p + 1 + r) := by positivity
    rw [← mul_div_assoc, show Y q * (2 ^ p * 2 ^ (p + 1 + r - 1 - q) * 2) = Y q * (2 ^ (p + 1 + r) * (2 * 2 ^ (p - q - 1))) by rw [e]]
    field_simp
  have hB : Y p * (2 ^ p * 2 ^ (p + 1 + r - 1 - p) * 2 / 2 ^ (p + 1 + r)) = Y p := by
    have e : (2:ℝ) ^ p * 2 ^ (p + 1 + r - 1 - p) * 2 = 2 ^ (p + 1 + r) := by
      have h1 : (2:ℝ) ^ p * 2 ^ (p + 1 + r - 1 - p) * 2 = 2 ^ (p + (p + 1 + r - 1 - p) + 1) := by
        rw [pow_succ, pow_add]
      rw [h1]; congr 1; omega
    rw [e, div_self (by positivity), mul_one]
  have hC : ∑ x ∈ Finset.range r,
      Y (p + 1 + x) * (2 ^ p * 2 ^ (p + 1 + r - 1 - (p + 1 + x)) * 2 / 2 ^ (p + 1 + r)) =
      ∑ k ∈ Finset.range r, Y (p + 1 + k) / 2 ^ (k + 1) := by
    refine Finset.sum_congr rfl fun x hx => ?_
    have hx' := Finset.mem_range.mp hx
    have e : (2:ℝ) ^ p * 2 ^ (p + 1 + r - 1 - (p + 1 + x)) * 2 * 2 ^ (x + 1) = 2 ^ (p + 1 + r) := by
      have h1 : (2:ℝ) ^ p * 2 ^ (p + 1 + r - 1 - (p + 1 + x)) * 2 * 2 ^ (x + 1) =
          2 ^ (p + (p + 1 + r - 1 - (p + 1 + x)) + 1 + (x + 1)) := by
        ring
      rw [h1]; congr 1; omega
    have h2 : (2:ℝ) ^ p * 2 ^ (p + 1 + r - 1 - (p + 1 + x)) * 2 / 2 ^ (p + 1 + r) = 1 / 2 ^ (x + 1) := by
      rw [div_eq_div_iff (by positivity) (by positivity)]; rw [one_mul, ← e]
    rw [h2]; ring
  have hD : ∑ k ∈ Finset.range (p + 1 + r), Y (p + 1 + k) / 2 ^ (k + 1) =
      ∑ k ∈ Finset.range r, Y (p + 1 + k) / 2 ^ (k + 1) := by
    rw [show p + 1 + r = r + (p + 1) by ring, Finset.sum_range_add]
    have : ∑ x ∈ Finset.range (p + 1), Y (p + 1 + (r + x)) / 2 ^ (r + x + 1) = 0 :=
      Finset.sum_eq_zero fun x _ => by rw [hY _ (by omega)]; simp
    rw [this, add_zero]
  rw [hD, hA, hB, hC]; ring


/-- The bit as a natural number. -/
def nb (c : Fin i → Bool) (t : ℕ) : ℕ := if h : t < i then (if c ⟨t, h⟩ then 1 else 0) else 0

lemma bn_eq (c : Fin i → Bool) (t : ℕ) : bn c t = (nb c t : ℝ) := by
  unfold bn nb; split_ifs <;> simp_all

lemma bn_rev (x : Fin i → Bool) {q : ℕ} (hq : q < i) :
    bn (x ∘ Fin.rev) q = bn x (i - 1 - q) := by
  have h2 : i - 1 - q < i := by omega
  have : (Fin.rev ⟨q, hq⟩ : Fin i) = ⟨i - 1 - q, h2⟩ := by
    apply Fin.ext; simp [Fin.val_rev]; omega
  simp only [bn, hq, h2, dite_true, Function.comp_apply, this]

lemma cval_rev (x : Fin i → Bool) :
    (cval x : ℝ) = ∑ q ∈ Finset.range i, bn (x ∘ Fin.rev) q * 2 ^ (i - 1 - q) := by
  rw [cval_eq, ← Finset.sum_range_reflect (fun t => bn x t * 2 ^ t) i]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [bn_rev x (Finset.mem_range.mp hq)]

lemma phi_nat (x c : Fin i → Bool) :
    ∃ N : ℕ, 2 * ((cval x : ℝ) * cval c / 2 ^ i) = Phi (x ∘ Fin.rev) c i + 2 * (N : ℝ) := by
  set y : Fin i → Bool := x ∘ Fin.rev with hy
  have hY : ∀ q, i ≤ q → bn y q = 0 := fun q hq => bn_ge y hq
  have step1 : 2 * ((cval x : ℝ) * cval c / 2 ^ i) = ∑ p ∈ Finset.range i, bn c p *
      ∑ q ∈ Finset.range i, bn y q * (2 ^ p * 2 ^ (i - 1 - q) * 2 / 2 ^ i) := by
    rw [cval_rev x, cval_eq c, Finset.sum_mul_sum, Finset.sum_comm, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  have step2 : ∀ p ∈ Finset.range i, bn c p * ∑ q ∈ Finset.range i,
      bn y q * (2 ^ p * 2 ^ (i - 1 - q) * 2 / 2 ^ i) =
      (bn c p * bn y p + ∑ k ∈ Finset.range i, bn c p * (bn y (p + 1 + k) / 2 ^ (k + 1))) +
        2 * (bn c p * ∑ q ∈ Finset.range p, bn y q * 2 ^ (p - q - 1)) := by
    intro p hp
    have hp' := Finset.mem_range.mp hp
    obtain ⟨r, hr⟩ : ∃ r, i = p + 1 + r := ⟨i - p - 1, by omega⟩
    have := per_p (fun q => bn y q) r p (fun q hq => hY q (by omega))
    rw [← hr] at this
    rw [this, ← Finset.mul_sum]
    ring
  refine ⟨∑ p ∈ Finset.range i, nb c p * ∑ q ∈ Finset.range p, nb y q * 2 ^ (p - q - 1), ?_⟩
  rw [step1, Finset.sum_congr rfl step2, Finset.sum_add_distrib, ← Finset.mul_sum]
  unfold Phi
  push_cast
  simp only [bn_eq]

lemma phi_ph (x c : Fin i → Bool) :
    ph (Phi (x ∘ Fin.rev) c i) = ph (2 * ((cval x : ℝ) * cval c / 2 ^ i)) := by
  obtain ⟨N, hN⟩ := phi_nat x c
  rw [hN, ph_add, ph_two_nat, mul_one]

/-! ### The matrix of the inverse quantum Fourier transform -/

/-- The kernel `exp(-2 pi I j c / 2^i)` of the inverse transform. -/
noncomputable def kern (x c : Fin i → Bool) : ℂ :=
  ph (2 * ((cval x : ℝ) * cval c / 2 ^ i))

lemma kern_eq (x c : Fin i → Bool) :
    kern x c = Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I) * ((cval x : ℂ) * cval c / 2 ^ i)) := by
  unfold kern ph; congr 1; push_cast; ring

lemma run_invQft_basis (V : Matrix σ σ ℂ) (x : Fin i → Bool) (w : σ → ℂ) :
    run V (invQft i) (fun cs => if cs.1 = x then w cs.2 else 0) =
      fun cs => rt ^ i * kern x cs.1 * w cs.2 := by
  unfold invQft
  rw [run_append, run_swapLayer_rev]
  have h : (fun cs : (Fin i → Bool) × σ =>
      (fun cs' : (Fin i → Bool) × σ => if cs'.1 = x then w cs'.2 else 0) (cs.1 ∘ Fin.rev, cs.2)) =
      Psi (x ∘ Fin.rev) w 0 := by
    rw [Psi_zero]
    funext ⟨c, s⟩
    have : (c ∘ Fin.rev = x) ↔ (c = x ∘ Fin.rev) := by
      constructor
      · rintro rfl; funext q; simp
      · rintro rfl; funext q; simp
    simp only [this]
  rw [h, run_stages V _ w i le_rfl]
  funext ⟨c, s⟩
  have hs : Supp (x ∘ Fin.rev) c i := fun q hq => absurd q.2 (by omega)
  simp only [Psi, if_pos hs, one_mul, kern, phi_ph]

/-- Matrix of the inverse quantum Fourier transform on counter bit strings (little-endian
numbers): the amplitude at `(c, s)` is `2^(-i/2) * sum_x exp(-2 pi I x c / 2^i) * psi (x, s)`. -/
theorem qft_matrix_sum (V : Matrix σ σ ℂ) (ψ : St i σ) (c : Fin i → Bool) (s : σ) :
    run V (invQft i) ψ (c, s) = rt ^ i * ∑ x : Fin i → Bool, kern x c * ψ (x, s) := by
  have hψ : ψ = ∑ x : Fin i → Bool, (fun cs : (Fin i → Bool) × σ =>
      if cs.1 = x then ψ (x, cs.2) else 0) := by
    funext ⟨c', s'⟩
    simp [Finset.sum_apply]
  conv_lhs => rw [hψ]
  rw [run_sum, Finset.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := congrFun (run_invQft_basis V x (fun s => ψ (x, s))) (c, s)
  rw [this]; ring

end U02W3
