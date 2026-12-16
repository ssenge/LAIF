import Mathlib
/-! List decoding for every gamma > 1: Lemma 19 and Theorem 20.

Statements:
* `nuSq d`, `nu d`      : nu_d^2 = prod_{p | d} p^(1 - 1/(p-1)) / (p-1)  (Lemma 12, nu_d^(-2) = prod (1-1/p) p^(1/(p-1))).
* `vJ J`                : v_J, v_J^(2J) = (J+1)^(J+1) / J^J.
* `IsChain`             : d_t = c, d_{i-1} p_i = d_i, p_i prime, d_0 in {1,2}.
* `lemma19a_nu_ge`      : d | c -> nu_c <= nu_d.
* `lemma19b_degree`     : phi(d_i) = p_i phi(d_{i-1}) or (p_i - 1) phi(d_{i-1}), degree <= P(c).
* `Good`, `Jleast`      : J least with v_J < gamma nu_c^(1/J).
* `theorem20_constants` : bound on J, J = 1 when gamma nu_c > 2, list bound 1 for J = 1, k*.
Not formalized here (they need the module-lattice setting of the cited paper, not available): the algebraic
statements of Lemma 19 (a),(c) about R_i as module lattice, and the algorithm of Theorem 20.

-/
open Real

namespace CycE

/-- `nu_d^2 = prod_{p | d} p^(1-1/(p-1))/(p-1)`; equals `rd_{Q(zeta_d)}^2/phi(d)^2`-normalised value of Lemma 12,
with `nu_1 = nu_2 = 1`. -/
noncomputable def nuSq (d : ℕ) : ℝ :=
  ∏ p ∈ d.primeFactors, ((p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1))

/-- `nu_d`. -/
noncomputable def nu (d : ℕ) : ℝ := Real.sqrt (nuSq d)

/-- `v_J` with `v_J^(2J) = (J+1)^(J+1)/J^J`, i.e. `v_J^J = J^(1/2) (1+1/J)^((J+1)/2)`. -/
noncomputable def vJ (J : ℕ) : ℝ := (((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J) ^ (1 / (2 * (J : ℝ)))

/-- Largest prime factor `P(c)`. -/
def bigP (c : ℕ) : ℕ := c.primeFactors.sup id

/-- Chain `d_t = c`, `d_{i-1} p_i = d_i`, `p_i` prime, `d_0 ∈ {1,2}`. -/
structure IsChain (c t : ℕ) (d p : ℕ → ℕ) : Prop where
  top : d t = c
  step : ∀ i, 1 ≤ i → i ≤ t → (p i).Prime ∧ d (i - 1) * p i = d i
  base : 1 ≤ d 0 ∧ d 0 ≤ 2

/-! ### constants -/

lemma factor_le_one {p : ℕ} (hp : p.Prime) :
    (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1) ≤ 1 := by
  by_cases h2 : p = 2
  · subst h2; norm_num
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast h3
  set m : ℝ := (p : ℝ) - 1 with hm
  have hm2 : 2 ≤ m := by rw [hm]; linarith
  have hm0 : 0 < m := by linarith
  have hp0 : (0 : ℝ) < p := by linarith
  -- p^(1/m) ≥ 1 + 1/m
  have key : 1 + 1 / m ≤ (p : ℝ) ^ (1 / m) := by
    by_contra hlt
    push_neg at hlt
    have hmn : m = ((p - 1 : ℕ) : ℝ) := by
      rw [hm]; push_cast [Nat.cast_sub hp.one_le]; ring
    have h1 : 0 ≤ (p : ℝ) ^ (1 / m) := by positivity
    have h2 : ((p : ℝ) ^ (1 / m)) ^ (p - 1) < (1 + 1 / m) ^ (p - 1) :=
      pow_lt_pow_left₀ hlt h1 (by omega)
    have h3 : ((p : ℝ) ^ (1 / m)) ^ (p - 1) = p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      have : (((p - 1 : ℕ) : ℝ)) = m := hmn.symm
      rw [this]; field_simp; simp
    have h4 : (1 + 1 / m) ^ (p - 1) ≤ Real.exp 1 := by
      have a : 1 + 1 / m ≤ Real.exp (1 / m) := by linarith [Real.add_one_le_exp (1 / m)]
      calc (1 + 1 / m) ^ (p - 1) ≤ (Real.exp (1 / m)) ^ (p - 1) :=
            pow_le_pow_left₀ (by positivity) a _
        _ = Real.exp 1 := by
            rw [← Real.exp_nat_mul]
            congr 1
            have : (((p - 1 : ℕ) : ℝ)) = m := hmn.symm
            rw [this]; field_simp
    have := Real.exp_one_lt_d9
    rw [h3] at h2
    linarith
  have hpos : 0 < (p : ℝ) ^ (1 / m) := by positivity
  have e : (p : ℝ) ^ (1 - 1 / m) = p / (p : ℝ) ^ (1 / m) := by
    rw [Real.rpow_sub hp0, Real.rpow_one]
  rw [e, div_div, div_le_one (by positivity)]
  have : (p : ℝ) = m + 1 := by rw [hm]; ring
  calc (p : ℝ) = m * (1 + 1 / m) := by rw [this]; field_simp
    _ ≤ m * (p : ℝ) ^ (1 / m) := by gcongr
    _ = (p : ℝ) ^ (1 / m) * m := by ring

lemma factor_pos {p : ℕ} (hp : p.Prime) :
    0 < (p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1) := by
  have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by
    have := hp.two_le; have : (2 : ℝ) ≤ p := by exact_mod_cast this
    linarith
  have : (0 : ℝ) < p := by have := hp.pos; exact_mod_cast this
  positivity

lemma nuSq_pos (d : ℕ) : 0 < nuSq d :=
  Finset.prod_pos fun p hp => factor_pos (Nat.prime_of_mem_primeFactors hp)

lemma nuSq_le_one (d : ℕ) : nuSq d ≤ 1 :=
  Finset.prod_le_one₀ (fun p hp => (factor_pos (Nat.prime_of_mem_primeFactors hp)).le)
    (fun p hp => factor_le_one (Nat.prime_of_mem_primeFactors hp))

lemma nu_pos (d : ℕ) : 0 < nu d := Real.sqrt_pos.2 (nuSq_pos d)

lemma nu_le_one (d : ℕ) : nu d ≤ 1 := by
  rw [nu]; exact Real.sqrt_le_one.2 (nuSq_le_one d)  

lemma nuSq_one : nuSq 1 = 1 := by simp [nuSq]
lemma nuSq_two : nuSq 2 = 1 := by
  simp [nuSq, Nat.primeFactors, Nat.primeFactorsList]
  norm_num

/-- Lemma 19(a), inequality: `d ∣ c` gives `nu_c ≤ nu_d`. -/
lemma nuSq_antitone {d c : ℕ} (hc : c ≠ 0) (h : d ∣ c) : nuSq c ≤ nuSq d := by
  unfold nuSq
  exact Finset.prod_le_prod_of_subset_of_le_one₀
    (Nat.primeFactors_mono h hc)
    (fun p hp => (factor_pos (Nat.prime_of_mem_primeFactors hp)).le)
    (fun p hp _ => factor_le_one (Nat.prime_of_mem_primeFactors hp))

lemma lemma19a_nu_ge {d c : ℕ} (hc : c ≠ 0) (h : d ∣ c) : nu c ≤ nu d :=
  Real.sqrt_le_sqrt (nuSq_antitone hc h)


/-! ### Lemma 19(b): the chain -/

lemma IsChain.dvd {c t : ℕ} {d p : ℕ → ℕ} (h : IsChain c t d p) :
    ∀ k, k ≤ t → d (t - k) ∣ c := by
  intro k
  induction k with
  | zero => intro _; simp [h.top]
  | succ k ih =>
    intro hk
    have hi := h.step (t - k) (by omega) (by omega)
    have e : t - k - 1 = t - (k + 1) := by omega
    rw [e] at hi
    exact (Dvd.intro _ hi.2).trans (ih (by omega))

lemma IsChain.dvd' {c t : ℕ} {d p : ℕ → ℕ} (h : IsChain c t d p) {i : ℕ} (hi : i ≤ t) :
    d i ∣ c := by
  have := h.dvd (t - i) (by omega)
  rwa [show t - (t - i) = i by omega] at this

lemma IsChain.pos {c t : ℕ} {d p : ℕ → ℕ} (h : IsChain c t d p) (hc : c ≠ 0) {i : ℕ}
    (hi : i ≤ t) : 0 < d i :=
  Nat.pos_of_dvd_of_pos (h.dvd' hi) (Nat.pos_of_ne_zero hc)

/-- The prime `p_i` divides `c`, hence `p_i ≤ P(c)`. -/
lemma IsChain.prime_le {c t : ℕ} {d p : ℕ → ℕ} (h : IsChain c t d p) (hc : c ≠ 0) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ t) : (p i).Prime ∧ p i ≤ bigP c := by
  have hs := h.step i h1 hi
  refine ⟨hs.1, ?_⟩
  have hd : p i ∣ c := (Dvd.intro_left _ hs.2).trans (h.dvd' hi)
  exact Finset.le_sup (f := id) (Nat.mem_primeFactors.2 ⟨hs.1, hd, hc⟩)

/-- Lemma 19(b): the degree `phi(d_i)/phi(d_{i-1})` is `p_i` or `p_i - 1`, at most `P(c)`. -/
theorem lemma19b_degree {c t : ℕ} {d p : ℕ → ℕ} (h : IsChain c t d p) (hc : c ≠ 0) {i : ℕ}
    (h1 : 1 ≤ i) (hi : i ≤ t) :
    ((d i).totient = p i * (d (i - 1)).totient ∨ (d i).totient = (p i - 1) * (d (i - 1)).totient)
    ∧ (d i).totient ≤ bigP c * (d (i - 1)).totient := by
  have hs := h.step i h1 hi
  have hp := hs.1
  have hle := (h.prime_le hc h1 hi).2
  rw [← hs.2, mul_comm]
  by_cases hdv : p i ∣ d (i - 1)
  · rw [Nat.totient_mul_of_prime_of_dvd hp hdv]
    exact ⟨Or.inl rfl, Nat.mul_le_mul_right _ hle⟩
  · rw [Nat.totient_mul_of_prime_of_not_dvd hp hdv]
    exact ⟨Or.inr rfl, Nat.mul_le_mul_right _ (by omega)⟩

/-- Every `nu_{d_i} ≥ nu_c` along the chain (Lemma 19(a), inequality). -/
theorem chain_nu_ge {c t : ℕ} {d p : ℕ → ℕ} (h : IsChain c t d p) (hc : c ≠ 0) {i : ℕ}
    (hi : i ≤ t) : nu c ≤ nu (d i) :=
  lemma19a_nu_ge hc (h.dvd' hi)

/-- The chain has at most `log_2 c` steps: `2^t ≤ c`. -/
theorem chain_length_le {c t : ℕ} {d p : ℕ → ℕ} (h : IsChain c t d p) : 2 ^ t ≤ c := by
  have key : ∀ k, k ≤ t → 2 ^ k * d (t - k) ≤ c := by
    intro k
    induction k with
    | zero => intro _; simp [h.top]
    | succ k ih =>
      intro hk
      have hi := h.step (t - k) (by omega) (by omega)
      have e : t - k - 1 = t - (k + 1) := by omega
      rw [e] at hi
      have h2 := hi.1.two_le
      calc 2 ^ (k + 1) * d (t - (k + 1)) = 2 ^ k * (2 * d (t - (k + 1))) := by ring
        _ ≤ 2 ^ k * (d (t - (k + 1)) * p (t - k)) := by
            apply Nat.mul_le_mul_left; rw [mul_comm]; exact Nat.mul_le_mul_left _ h2
        _ = 2 ^ k * d (t - k) := by rw [hi.2]
        _ ≤ c := ih (by omega)
  have := key t le_rfl
  simp only [Nat.sub_self] at this
  have h0 := h.base.1
  calc 2 ^ t ≤ 2 ^ t * d 0 := Nat.le_mul_of_pos_right _ h0
    _ ≤ c := this

/-- A chain exists for every `c ≥ 1`. -/
theorem exists_chain : ∀ c : ℕ, 1 ≤ c → ∃ t d p, IsChain c t d p := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
    intro hc
    by_cases h2 : c ≤ 2
    · exact ⟨0, fun _ => c, fun _ => 1, ⟨rfl, fun i h1 hi => by omega, hc, h2⟩⟩
    · push_neg at h2
      have hq : c.minFac.Prime := Nat.minFac_prime (by omega)
      have hqd : c.minFac ∣ c := Nat.minFac_dvd c
      obtain ⟨m, hm⟩ := hqd
      have hmpos : 1 ≤ m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; omega
        · exact h
      have hmlt : m < c := by
        have := hq.two_le
        nlinarith
      obtain ⟨t, d, p, hch⟩ := ih m hmlt hmpos
      refine ⟨t + 1, fun i => if i = t + 1 then c else d i,
        fun i => if i = t + 1 then c.minFac else p i, ⟨by simp, ?_, ?_⟩⟩
      · intro i h1 hi
        by_cases e : i = t + 1
        · subst e
          simp only [if_true, Nat.add_sub_cancel]
          refine ⟨hq, ?_⟩
          rw [if_neg (by omega), hch.top]
          rw [mul_comm]; exact hm.symm
        · have hi' : i ≤ t := by omega
          have hs := hch.step i h1 hi'
          simp only [if_neg e, if_neg (show i - 1 ≠ t + 1 by omega)]
          exact hs
      · simpa [show (0 : ℕ) ≠ t + 1 by omega] using hch.base

/-! ### the constants v_J and the least J -/

lemma vJ_base_pos {J : ℕ} (hJ : 1 ≤ J) : 0 < ((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J := by
  have : (0 : ℝ) < J := by exact_mod_cast hJ
  positivity

lemma vJ_pos {J : ℕ} (hJ : 1 ≤ J) : 0 < vJ J := by
  unfold vJ; exact Real.rpow_pos_of_pos (vJ_base_pos hJ) _

lemma vJ_pow {J : ℕ} (hJ : 1 ≤ J) : vJ J ^ (2 * J) = ((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J := by
  unfold vJ
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [← Real.rpow_natCast, ← Real.rpow_mul (vJ_base_pos hJ).le]
  have : (1 / (2 * (J : ℝ))) * ((2 * J : ℕ) : ℝ) = 1 := by
    push_cast; field_simp
  rw [this, Real.rpow_one]

lemma vJ_one : vJ 1 = 2 := by
  have h := vJ_pow (J := 1) le_rfl
  norm_num at h
  have hp := vJ_pos (J := 1) le_rfl
  nlinarith

/-- Comparison with `n`-th powers (as in the proof of Theorem 20): for `J ≥ 1`, `γ > 0`,
`v_J < γ ν_c^(1/J)` iff `(J+1)^(J+1)/J^J < γ^(2J) ν_c^2`. -/
lemma vJ_lt_iff {J : ℕ} (hJ : 1 ≤ J) {γ : ℝ} (hγ : 0 < γ) (c : ℕ) :
    vJ J < γ * nu c ^ (1 / (J : ℝ)) ↔
      ((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J < γ ^ (2 * J) * nuSq c := by
  have hn := nu_pos c
  have hJ0 : (J : ℝ) ≠ 0 := by have : (0 : ℝ) < J := by exact_mod_cast hJ
                               exact this.ne'
  have hR : 0 < γ * nu c ^ (1 / (J : ℝ)) := by positivity
  have e : (γ * nu c ^ (1 / (J : ℝ))) ^ (2 * J) = γ ^ (2 * J) * nuSq c := by
    rw [mul_pow, pow_mul' (nu c ^ (1 / (J : ℝ))) 2 J, ← Real.rpow_natCast (nu c ^ (1 / (J : ℝ))) J,
      ← Real.rpow_mul hn.le]
    have : 1 / (J : ℝ) * (J : ℝ) = 1 := by field_simp
    rw [this, Real.rpow_one, nu, Real.sq_sqrt (nuSq_pos c).le]
  rw [← e, ← vJ_pow hJ]
  exact (pow_lt_pow_iff_left₀ (vJ_pos hJ).le hR.le (by omega)).symm

/-- `J` is admissible: `1 ≤ J` and `v_J < γ ν_c^(1/J)`. -/
def Good (γ : ℝ) (c J : ℕ) : Prop := 1 ≤ J ∧ vJ J < γ * nu c ^ (1 / (J : ℝ))

/-- The least integer `J` with `v_J < γ ν_c^(1/J)` (and `0` if there is none). -/
noncomputable def Jleast (γ : ℝ) (c : ℕ) : ℕ := by
  classical
  exact if h : ∃ J, Good γ c J then Nat.find h else 0

/-- `J_1(x)`: the least `J ≥ 1` with `v_J < x`. -/
noncomputable def J1 (x : ℝ) : ℕ := by
  classical
  exact if h : ∃ J, 1 ≤ J ∧ vJ J < x then Nat.find h else 0

/-- Properties of `v_J` from [1, Lemma 11.12] (monotone decrease, `v_J → 1`), which Theorem 20
uses; they are proved below (`vJProps_holds`). -/
def VJProps : Prop :=
  (∀ J K : ℕ, 1 ≤ J → J ≤ K → vJ K ≤ vJ J) ∧ (∀ x : ℝ, 1 < x → ∃ J, 1 ≤ J ∧ vJ J < x)

lemma Good_of_ge {γ : ℝ} {c : ℕ} (hV : VJProps) (hγ : 1 < γ) (hc : c ≠ 0) :
    ∀ J, J1 (Real.sqrt γ) ≤ J → 1 ≤ J → 2 * Real.log (1 / nu c) / Real.log γ ≤ J → Good γ c J := by
  intro J hJ1 hJ hJ2
  have hs : 1 < Real.sqrt γ := by rw [Real.lt_sqrt (by norm_num)]; linarith
  obtain ⟨K, hK1, hK⟩ := hV.2 _ hs
  have hex : ∃ J, 1 ≤ J ∧ vJ J < Real.sqrt γ := ⟨K, hK1, hK⟩
  have hJ1good : 1 ≤ J1 (Real.sqrt γ) ∧ vJ (J1 (Real.sqrt γ)) < Real.sqrt γ := by
    classical
    have : J1 (Real.sqrt γ) = Nat.find hex := by unfold J1; simp [hex]
    rw [this]; exact Nat.find_spec hex
  refine ⟨hJ, ?_⟩
  have hv : vJ J < Real.sqrt γ := lt_of_le_of_lt (hV.1 _ _ hJ1good.1 hJ1) hJ1good.2
  have hJr : (0 : ℝ) < J := by exact_mod_cast hJ
  have hlg : 0 < Real.log γ := Real.log_pos hγ
  have hn := nu_pos c
  -- nu^(1/J) ≥ 1/sqrt γ
  have h1 : Real.log (1 / nu c) ≤ J * (Real.log γ / 2) := by
    have := (div_le_iff₀ hlg).1 hJ2
    linarith
  have h2 : 1 / Real.sqrt γ ≤ nu c ^ (1 / (J : ℝ)) := by
    rw [Real.rpow_def_of_pos hn]
    have hsg : Real.sqrt γ = Real.exp (Real.log γ / 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (by linarith)]; ring_nf
    rw [hsg, one_div, ← Real.exp_neg]
    apply Real.exp_le_exp.2
    have : Real.log (1 / nu c) = - Real.log (nu c) := by rw [one_div, Real.log_inv]
    rw [this] at h1
    have : -(Real.log γ / 2) ≤ Real.log (nu c) * (1 / (J : ℝ)) := by
      rw [← div_eq_mul_one_div, le_div_iff₀ hJr]; linarith
    exact this
  have hsq : 0 < Real.sqrt γ := Real.sqrt_pos.2 (by linarith)
  calc vJ J < Real.sqrt γ := hv
    _ = γ * (1 / Real.sqrt γ) := by
        field_simp; exact Real.sq_sqrt (show (0:ℝ) ≤ γ by linarith)
    _ ≤ γ * nu c ^ (1 / (J : ℝ)) := by gcongr

/-! ### proof of the properties of `v_J` -/

/-- `g(x) = log(1+x)/x + log(1+1/x)`; `v_J = exp(g(J)/2)`. -/
noncomputable def gfun (x : ℝ) : ℝ := Real.log (1 + x) / x + Real.log (1 + 1 / x)

lemma vJ_eq_exp {J : ℕ} (hJ : 1 ≤ J) : vJ J = Real.exp (gfun J / 2) := by
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  unfold vJ
  rw [Real.rpow_def_of_pos (vJ_base_pos hJ)]
  congr 1
  rw [Real.log_div (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  unfold gfun
  have e1 : (1 : ℝ) + 1 / J = ((J : ℝ) + 1) / J := by field_simp
  rw [e1, Real.log_div (by positivity) hJ0.ne']
  have e2 : (1 : ℝ) + J = J + 1 := by ring
  rw [e2]
  push_cast
  field_simp
  ring

lemma log_div_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    Real.log (1 + b) / b ≤ Real.log (1 + a) / a := by
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - a / b) (w₂ := a / b) (p₁ := 1)
    (p₂ := 1 + b) (sub_nonneg.2 ((div_le_one hb).2 hab)) (by positivity) (by positivity)
    (by positivity) (by ring)
  have hr : (1 : ℝ) ^ (1 - a / b) * (1 + b) ^ (a / b) ≤ 1 - a / b + a / b * (1 + b) := by
    rw [mul_one] at h; exact h
  rw [Real.one_rpow, one_mul] at hr
  have e : 1 - a / b + a / b * (1 + b) = 1 + a := by field_simp; ring
  rw [e] at hr
  have := Real.log_le_log (by positivity) hr
  rw [Real.log_rpow (by positivity)] at this
  rw [div_le_div_iff₀ hb ha]
  have h2 : a / b * Real.log (1 + b) * b = a * Real.log (1 + b) := by field_simp
  nlinarith [mul_le_mul_of_nonneg_right this hb.le]

lemma gfun_antitone {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) : gfun b ≤ gfun a := by
  unfold gfun
  have h1 := log_div_antitone ha hab
  have hb : 0 < b := lt_of_lt_of_le ha hab
  have h2 : Real.log (1 + 1 / b) ≤ Real.log (1 + 1 / a) := by
    apply Real.log_le_log (by positivity)
    have : 1 / b ≤ 1 / a := one_div_le_one_div_of_le ha hab
    linarith
  linarith

lemma vJ_antitone : ∀ J K : ℕ, 1 ≤ J → J ≤ K → vJ K ≤ vJ J := by
  intro J K hJ hJK
  have hK : 1 ≤ K := le_trans hJ hJK
  rw [vJ_eq_exp hJ, vJ_eq_exp hK]
  apply Real.exp_le_exp.2
  have : gfun K ≤ gfun J := gfun_antitone (by exact_mod_cast hJ) (by exact_mod_cast hJK)
  linarith

lemma gfun_le {x : ℝ} (hx : 1 ≤ x) : gfun x ≤ 4 / Real.sqrt x := by
  have hx0 : 0 < x := by linarith
  have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx0
  have hss : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
  have hs1 : 1 ≤ Real.sqrt x := by rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx
  unfold gfun
  -- log(1+x) ≤ 2 (sqrt(1+x) - 1) ≤ 2 sqrt(2x) ≤ 3 sqrt x
  have h1 : Real.log (1 + x) ≤ 3 * Real.sqrt x := by
    have hq : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.2 (by linarith)
    have := Real.log_le_sub_one_of_pos hq
    rw [Real.log_sqrt (by linarith)] at this
    have hle : Real.sqrt (1 + x) ≤ 3 / 2 * Real.sqrt x :=
      Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith⟩
    nlinarith
  have h2 : Real.log (1 + 1 / x) ≤ 1 / x := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / x by positivity)
    linarith
  have h3 : Real.log (1 + x) / x ≤ 3 / Real.sqrt x := by
    rw [div_le_div_iff₀ hx0 hs]
    nlinarith
  have h4 : 1 / x ≤ 1 / Real.sqrt x := by
    apply one_div_le_one_div_of_le hs
    nlinarith
  have : 4 / Real.sqrt x = 3 / Real.sqrt x + 1 / Real.sqrt x := by ring
  linarith

lemma vJ_exists : ∀ x : ℝ, 1 < x → ∃ J : ℕ, 1 ≤ J ∧ vJ J < x := by
  intro x hx
  have hl : 0 < Real.log x := Real.log_pos hx
  obtain ⟨J, hJ⟩ := exists_nat_gt ((2 / Real.log x) ^ 2 + 1)
  have hJ1 : 1 ≤ J := by
    have : (1 : ℝ) < J := by nlinarith [sq_nonneg (2 / Real.log x)]
    exact_mod_cast this.le
  refine ⟨J, hJ1, ?_⟩
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ1
  rw [vJ_eq_exp hJ1]
  have hg := gfun_le hJ0
  have hsq : 2 / Real.log x < Real.sqrt J := by
    rw [Real.lt_sqrt (by positivity)]
    linarith
  have hs : 0 < Real.sqrt J := Real.sqrt_pos.2 (by linarith)
  have : 4 / Real.sqrt J < 2 * Real.log x := by
    rw [div_lt_iff₀ hs]
    rw [div_lt_iff₀ hl] at hsq
    nlinarith
  calc Real.exp (gfun J / 2) < Real.exp (Real.log x) := Real.exp_lt_exp.2 (by linarith)
    _ = x := Real.exp_log (by linarith)

theorem vJProps_holds : VJProps := ⟨vJ_antitone, vJ_exists⟩

/-! ### `ln(1/nu_c) ≤ 0.112 ω(c)` -/

/-- The per-prime quantity `-log f(p) = log(p-1) - (1 - 1/(p-1)) log p` is at most `0.224`. -/
lemma neg_log_factor_le {p : ℕ} (hp : p.Prime) :
    -0.224 ≤ Real.log ((p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1)) := by
  have hp2 := hp.two_le
  have hpr : (2 : ℝ) ≤ p := by exact_mod_cast hp2
  have hp0 : (0 : ℝ) < p := by linarith
  have hm1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
  have hm0 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have l2a := Real.log_two_lt_d9
  have l2b := Real.log_two_gt_d9
  rw [Real.log_div (by positivity) hm0.ne', Real.log_rpow hp0]
  set m : ℝ := (p : ℝ) - 1 with hm
  have hpm : (p : ℝ) = m + 1 := by rw [hm]; ring
  -- helper: log m - (1 - 1/m) log (m+1) ≤ log(m+1)/m - 1/(m+1)
  have helper : Real.log m - (1 - 1 / m) * Real.log (m + 1) ≤ Real.log (m + 1) / m - 1 / (m + 1) := by
    have h := Real.log_le_sub_one_of_pos (show 0 < m / (m + 1) by positivity)
    rw [Real.log_div hm0.ne' (by positivity)] at h
    have e : m / (m + 1) - 1 = -(1 / (m + 1)) := by field_simp; ring
    rw [e] at h
    have : (1 - 1 / m) * Real.log (m + 1) = Real.log (m + 1) - Real.log (m + 1) / m := by ring
    rw [this]; linarith
  rw [hpm]
  have key : Real.log m - (1 - 1 / m) * Real.log (m + 1) ≤ 0.224 := by
    by_cases h2 : p = 2
    · have : m = 1 := by rw [hm, h2]; norm_num
      rw [this]; norm_num
    by_cases h3 : p = 3
    · have : m = 2 := by rw [hm, h3]; norm_num
      rw [this]
      have : 1 < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]; linarith [Real.exp_one_lt_d9]
      norm_num; linarith
    by_cases h5 : p = 5
    · have : m = 4 := by rw [hm, h5]; norm_num
      rw [this] at helper ⊢
      have h54 : Real.log 5 ≤ 2 * Real.log 2 + 1 / 4 := by
        have a := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 / 4 by norm_num)
        rw [Real.log_div (by norm_num) (by norm_num)] at a
        have b : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
        norm_num at a ⊢; linarith
      norm_num at helper ⊢; linarith
    by_cases h7 : p = 7
    · have : m = 6 := by rw [hm, h7]; norm_num
      rw [this] at helper ⊢
      have h78 : Real.log 7 ≤ 3 * Real.log 2 := by
        have := Real.log_le_log (by norm_num) (show (7 : ℝ) ≤ 8 by norm_num)
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at this; norm_num at this ⊢; linarith
      norm_num at helper ⊢; linarith
    have h11 : 11 ≤ p := by
      by_contra hlt
      push_neg at hlt
      interval_cases p <;> first | omega | exact absurd hp (by norm_num)
    have hm10 : (10 : ℝ) ≤ m := by rw [hm]; have : (11 : ℝ) ≤ p := by exact_mod_cast h11
                                   linarith
    have hh := log_div_antitone (show (0 : ℝ) < 10 by norm_num) hm10
    rw [add_comm 1 m] at hh
    by_cases h22 : p ≤ 22
    · have hp22 : (p : ℝ) ≤ 22 := by exact_mod_cast h22
      have l11 : Real.log (1 + 10) ≤ 3 * Real.log 2 + 3 / 8 := by
        have a := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 11 / 8 by norm_num)
        rw [Real.log_div (by norm_num) (by norm_num)] at a
        have b : Real.log 8 = 3 * Real.log 2 := by
          rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; norm_num
        norm_num at a ⊢; linarith
      have : 1 / (m + 1) ≥ 1 / 22 := by
        exact one_div_le_one_div_of_le (by linarith) (by linarith)
      have e : (1 : ℝ) + 10 = 11 := by norm_num
      rw [e] at hh l11
      linarith
    · have hm22 : (22 : ℝ) ≤ m := by
        rw [hm]; have : (23 : ℝ) ≤ p := by exact_mod_cast (by omega : 23 ≤ p)
        linarith
      have hh2 := log_div_antitone (show (0 : ℝ) < 22 by norm_num) hm22
      rw [add_comm 1 m] at hh2
      have l23 : Real.log (1 + 22) ≤ 5 * Real.log 2 := by
        have := Real.log_le_log (by norm_num) (show (1 + 22 : ℝ) ≤ 32 by norm_num)
        rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow] at this; norm_num at this ⊢; linarith
      have : 0 ≤ 1 / (m + 1) := by positivity
      have e : (1 : ℝ) + 22 = 23 := by norm_num
      rw [e] at hh2 l23
      have : Real.log 23 ≤ 5 * Real.log 2 := l23
      linarith
  linarith

theorem log_inv_nu_le (c : ℕ) :
    Real.log (1 / nu c) ≤ 0.112 * (c.primeFactors.card : ℝ) := by
  have hn := nu_pos c
  have e : Real.log (1 / nu c) = -(Real.log (nuSq c) / 2) := by
    rw [one_div, Real.log_inv, nu, Real.log_sqrt (nuSq_pos c).le]
  rw [e]
  have : Real.log (nuSq c) = ∑ p ∈ c.primeFactors,
      Real.log ((p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1)) := by
    unfold nuSq
    rw [Real.log_prod]
    intro p hp; exact (factor_pos (Nat.prime_of_mem_primeFactors hp)).ne'
  rw [this]
  have h2 : ∑ p ∈ c.primeFactors, (-0.224 : ℝ) ≤ ∑ p ∈ c.primeFactors,
      Real.log ((p : ℝ) ^ (1 - 1 / ((p : ℝ) - 1)) / ((p : ℝ) - 1)) :=
    Finset.sum_le_sum fun p hp => neg_log_factor_le (Nat.prime_of_mem_primeFactors hp)
  rw [Finset.sum_const, nsmul_eq_mul] at h2
  linarith

/-! ### Theorem 20: the constants -/

/-- Bound `(1 + 2/v_J)^(J-1)` on the number of list elements. -/
noncomputable def listBound (γ : ℝ) (c : ℕ) : ℝ :=
  (1 + 2 / vJ (Jleast γ c)) ^ (Jleast γ c - 1)

/-- `k* = max {k + 1, (J - 1) r + 1}` with `r = P(c)`. -/
def kstar (k c J : ℕ) : ℕ := max (k + 1) ((J - 1) * bigP c + 1)

lemma Jleast_spec {γ : ℝ} {c : ℕ} (h : ∃ J, Good γ c J) : Good γ c (Jleast γ c) := by
  classical
  unfold Jleast; simp only [h, dif_pos]; exact Nat.find_spec h

lemma Jleast_le {γ : ℝ} {c J : ℕ} (h : Good γ c J) : Jleast γ c ≤ J := by
  classical
  have hex : ∃ J, Good γ c J := ⟨J, h⟩
  unfold Jleast; simp only [hex, dif_pos]; exact Nat.find_min' hex h

lemma J1_spec {x : ℝ} (hx : 1 < x) : 1 ≤ J1 x ∧ vJ (J1 x) < x := by
  classical
  have hex := vJ_exists x hx
  unfold J1; simp only [hex, dif_pos]; exact Nat.find_spec hex

lemma bigP_ge_two {c : ℕ} (hc : 2 ≤ c) : 2 ≤ bigP c := by
  have hmem : c.minFac ∈ c.primeFactors :=
    Nat.mem_primeFactors.2 ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd c, by omega⟩
  exact le_trans (Nat.minFac_prime (by omega)).two_le (Finset.le_sup (f := id) hmem)

/-- **Theorem 20 (constants).**  For `c ≥ 3` and rational `γ > 1`: the least `J` with
`v_J < γ ν_c^(1/J)` exists; `J ≤ max {J_1(√γ), ⌈2 ln(1/ν_c)/ln γ⌉}`; `ln(1/ν_c) ≤ 0.112 ω(c)`;
for `γ ν_c > 2` one has `J = 1` and the list bound is `1`; and `J + 1 ≤ 2 k*`. -/
theorem theorem20_constants (γ : ℚ) (hγ : 1 < γ) (c : ℕ) (hc : 3 ≤ c) :
    Good (γ : ℝ) c (Jleast γ c)
    ∧ (∀ J, Good (γ : ℝ) c J → Jleast γ c ≤ J)
    ∧ Jleast γ c ≤ max (J1 (Real.sqrt γ)) ⌈2 * Real.log (1 / nu c) / Real.log γ⌉₊
    ∧ Real.log (1 / nu c) ≤ 0.112 * (c.primeFactors.card : ℝ)
    ∧ (2 < (γ : ℝ) * nu c → Jleast γ c = 1 ∧ listBound γ c = 1)
    ∧ (∀ k, Jleast γ c + 1 ≤ 2 * kstar k c (Jleast γ c)) := by
  have hγR : (1 : ℝ) < γ := by exact_mod_cast hγ
  have hc0 : c ≠ 0 := by omega
  have hs : 1 < Real.sqrt γ := by rw [Real.lt_sqrt (by norm_num)]; linarith
  have hJ1 := J1_spec hs
  set J' := max (J1 (Real.sqrt γ)) ⌈2 * Real.log (1 / nu c) / Real.log γ⌉₊ with hJ'
  have hgood : Good (γ : ℝ) c J' :=
    Good_of_ge vJProps_holds hγR hc0 J' (le_max_left _ _) (le_trans hJ1.1 (le_max_left _ _))
      (le_trans (Nat.le_ceil _) (by exact_mod_cast le_max_right _ _))
  have hspec := Jleast_spec ⟨J', hgood⟩
  refine ⟨hspec, fun J hJ => Jleast_le hJ, Jleast_le hgood, log_inv_nu_le c, ?_, ?_⟩
  · intro h2
    have g1 : Good (γ : ℝ) c 1 := by
      refine ⟨le_rfl, ?_⟩
      rw [vJ_one]; simpa using h2
    have : Jleast γ c = 1 := le_antisymm (Jleast_le g1) hspec.1
    refine ⟨this, ?_⟩
    unfold listBound; rw [this]; simp
  · intro k
    have hr := bigP_ge_two (show 2 ≤ c by omega)
    have h1 := hspec.1
    unfold kstar
    have : (Jleast γ c - 1) * 2 ≤ (Jleast γ c - 1) * bigP c := Nat.mul_le_mul_left _ hr
    have := le_max_right (k + 1) ((Jleast γ c - 1) * bigP c + 1)
    omega

/-! ### non-vacuity (content) -/

lemma one_lt_vJ {J : ℕ} (hJ : 1 ≤ J) : 1 < vJ J := by
  by_contra h
  push_neg at h
  have h1 : vJ J ^ (2 * J) ≤ 1 := pow_le_one₀ (vJ_pos hJ).le h
  rw [vJ_pow hJ] at h1
  have hJ0 : (0 : ℝ) < J := by exact_mod_cast hJ
  rw [div_le_one (by positivity)] at h1
  have : (J : ℝ) ^ J < ((J : ℝ) + 1) ^ (J + 1) := by
    calc (J : ℝ) ^ J < ((J : ℝ) + 1) ^ J := pow_lt_pow_left₀ (by linarith) hJ0.le (by omega)
      _ ≤ ((J : ℝ) + 1) ^ (J + 1) := pow_le_pow_right₀ (by linarith) (by omega)
  linarith

/-- The conclusion fails without `γ > 1`: for `γ = 1` no admissible `J` exists. -/
theorem theorem20_needs_gamma_gt_one (c : ℕ) : ¬ ∃ J, Good (1 : ℝ) c J := by
  rintro ⟨J, hJ, h⟩
  have h1 := one_lt_vJ hJ
  have h2 : nu c ^ (1 / (J : ℝ)) ≤ 1 := Real.rpow_le_one (nu_pos c).le (nu_le_one c) (by positivity)
  linarith

/-- Instance: `c = 9`, `γ = 3/2` has `J = 3`, and `c = 9`, `γ = 2` has `J = 2`. -/
lemma nuSq_nine : nuSq 9 = Real.sqrt 3 / 2 := by
  have : (9 : ℕ).primeFactors = {3} := by
    rw [show (9 : ℕ) = 3 ^ 2 by norm_num, Nat.primeFactors_prime_pow (by norm_num) Nat.prime_three]
  unfold nuSq; rw [this]; simp only [Finset.prod_singleton]
  norm_num
  rw [Real.sqrt_eq_rpow]

lemma sqrt3_bounds : 1.7305 < Real.sqrt 3 ∧ Real.sqrt 3 < 1.7321 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

theorem instance_nine_threehalves : Jleast ((3 / 2 : ℚ) : ℝ) 9 = 3 := by
  have hb := sqrt3_bounds
  have key : ∀ J, 1 ≤ J → (Good (((3 / 2 : ℚ)) : ℝ) 9 J ↔
      (((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J < (((3 / 2 : ℚ)) : ℝ) ^ (2 * J) * (Real.sqrt 3 / 2))) := by
    intro J hJ
    unfold Good
    rw [vJ_lt_iff hJ (by norm_num) 9, nuSq_nine]
    simp [hJ]
  have g3 : Good (((3 / 2 : ℚ)) : ℝ) 9 3 := by
    rw [key 3 (by norm_num)]; push_cast; norm_num; nlinarith [hb.1]
  have n1 : ¬ Good (((3 / 2 : ℚ)) : ℝ) 9 1 := by
    rw [key 1 (by norm_num)]; push_cast; norm_num; nlinarith [hb.2]
  have n2 : ¬ Good (((3 / 2 : ℚ)) : ℝ) 9 2 := by
    rw [key 2 (by norm_num)]; push_cast; norm_num; nlinarith [hb.2]
  have hs := Jleast_spec (γ := (((3 / 2 : ℚ)) : ℝ)) (c := 9) ⟨3, g3⟩
  have hle := Jleast_le g3
  have : Jleast (((3 / 2 : ℚ)) : ℝ) 9 ≠ 1 := fun h => n1 (h ▸ hs)
  have : Jleast (((3 / 2 : ℚ)) : ℝ) 9 ≠ 2 := fun h => n2 (h ▸ hs)
  have := hs.1
  omega

theorem instance_nine_two : Jleast ((2 : ℚ) : ℝ) 9 = 2 := by
  have hb := sqrt3_bounds
  have key : ∀ J, 1 ≤ J → (Good (((2 : ℚ)) : ℝ) 9 J ↔
      (((J : ℝ) + 1) ^ (J + 1) / (J : ℝ) ^ J < (((2 : ℚ)) : ℝ) ^ (2 * J) * (Real.sqrt 3 / 2))) := by
    intro J hJ
    unfold Good
    rw [vJ_lt_iff hJ (by norm_num) 9, nuSq_nine]
    simp [hJ]
  have g2 : Good (((2 : ℚ)) : ℝ) 9 2 := by
    rw [key 2 (by norm_num)]; push_cast; norm_num; nlinarith [hb.1]
  have n1 : ¬ Good (((2 : ℚ)) : ℝ) 9 1 := by
    rw [key 1 (by norm_num)]; push_cast; norm_num; nlinarith [hb.2]
  have hs := Jleast_spec (γ := (((2 : ℚ)) : ℝ)) (c := 9) ⟨2, g2⟩
  have hle := Jleast_le g2
  have : Jleast (((2 : ℚ)) : ℝ) 9 ≠ 1 := fun h => n1 (h ▸ hs)
  have := hs.1
  omega

#print axioms theorem20_constants
#print axioms theorem20_needs_gamma_gt_one
#print axioms instance_nine_threehalves
#print axioms instance_nine_two
#print axioms lemma19a_nu_ge
#print axioms lemma19b_degree
#print axioms chain_length_le
#print axioms exists_chain

end CycE
