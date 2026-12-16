import Mathlib
import MlweB
/-! Corollaries 4 and 6 (spherical noise) and Theorem 5 (all conductors)


Statements.  The lattice and quantum content of [1, Theorem C] and [1, Section 22]
is not formalized: a reduction is an abstract predicate `Red c P F` ("a quantum algorithm
reduces approximate search SVP of the stated type, within the factor F, to a solver with
parameters P over the conductor c").  The proof steps of the written proof that are not
arithmetic are taken as named hypotheses (`Prop`-valued definitions).
* `Thm5aStmt`         Theorem 5(a) (Theorem 1 is the case c = 2N, N a power of two).
* `Thm5bStmt`         Theorem 5(b).
* `Cor6Stmt`          Corollary 6 (Corollary 4 is the case c = 2N).
* `thm5a_of_core`     Theorem 5(a) from the iteration hypothesis `IterCore`.
* `thm5b_of_a`        Theorem 5(b) from 5(a) and the hypothesis `Lemma25Transfer`.
* `cor6_of_core`      Corollary 6 from `Thm5aStmt` and the hypothesis `SphereRescale`.
Non-vacuity: `iterCore_nonvac`, `sphereRescale_nonvac`, `lemma25_nonvac`, `basic_nonvac`.
-/
open Real

namespace MlweC

/-! ## Parameters -/

/-- Parameters of a solver and of a module lattice: the ring degree `N = φ(c)`, the rank `d`, the
solver rank `k`, number of samples `m`, modulus `q`, bit length `ℓ`, noise rate `α`, advantage
`δ`. -/
structure Par where
  N : ℕ
  d : ℕ
  k : ℕ
  m : ℕ
  q : ℕ
  ℓ : ℕ
  α : ℝ
  δ : ℝ

/-- The lattice dimension `n = N d`. -/
def Par.n (P : Par) : ℕ := P.N * P.d

/-- Standing hypotheses of Theorem 1 / Theorem 5. -/
def Basic (P : Par) : Prop :=
  1 ≤ P.d ∧ P.d ≤ P.k ∧ 1 ≤ P.m ∧ 2 ≤ P.q ∧ 2 ≤ P.n ∧ 1 ≤ P.ℓ ∧ 0 < P.α ∧ P.α < 1 ∧
  0 < P.δ ∧ P.δ ≤ 1

/-- `ε = (δ/(n m ln(2/α)))^C`. -/
noncomputable def eps (C : ℝ) (P : Par) : ℝ :=
  (P.δ / (P.n * P.m * log (2 / P.α))) ^ C

/-- `κ² = ln(1/ε) + ln ℓ`. -/
noncomputable def kappaSq (C : ℝ) (P : Par) : ℝ := log (1 / eps C P) + log P.ℓ

/-- `κ = (ln(1/ε) + ln ℓ)^{1/2}`. -/
noncomputable def kappa (C : ℝ) (P : Par) : ℝ := sqrt (kappaSq C P)

/-- The quantity `n m ln(2/α)/δ` inside the logarithm of `1/ε`. -/
noncomputable def X (P : Par) : ℝ := P.n * P.m * log (2 / P.α) / P.δ

lemma basic_X_gt {P : Par} (h : Basic P) : 2 * log 2 ≤ X P ∧ 1 < X P := by
  obtain ⟨hd, hdk, hm, hq, hn, hl, ha0, ha1, hδ0, hδ1⟩ := h
  have hL : log 2 < log (2 / P.α) := by
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ ha0]; nlinarith
  have hl2 := Real.log_two_gt_d9
  have hn' : (2 : ℝ) ≤ P.n := by exact_mod_cast hn
  have hm' : (1 : ℝ) ≤ P.m := by exact_mod_cast hm
  have h1 : 2 * log 2 ≤ P.n * P.m * log (2 / P.α) := by
    have : (2:ℝ) * 1 ≤ P.n * P.m := by nlinarith
    nlinarith
  have h2 : P.n * P.m * log (2 / P.α) ≤ X P := by
    unfold X; rw [le_div_iff₀ hδ0]; nlinarith [mul_pos (by positivity : (0:ℝ) < P.n * P.m) (by linarith : 0 < log (2 / P.α))]
  exact ⟨by linarith, by linarith⟩

lemma kappaSq_eq {C : ℝ} {P : Par} (h : Basic P) : kappaSq C P = C * log (X P) + log P.ℓ := by
  obtain ⟨hX, hX1⟩ := basic_X_gt h
  have hx : 0 < X P := by linarith
  have : P.δ / (P.n * P.m * log (2 / P.α)) = (X P)⁻¹ := by
    unfold X; rw [inv_div]
  unfold kappaSq eps
  rw [this, one_div, ← Real.rpow_neg (by positivity) , inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv, Real.log_rpow hx]


lemma logX_pos {P : Par} (h : Basic P) : 0 < log (X P) := Real.log_pos (basic_X_gt h).2

lemma kappaSq_nonneg {C : ℝ} {P : Par} (h : Basic P) (hC : 0 ≤ C) : 0 ≤ kappaSq C P := by
  rw [kappaSq_eq h]
  have := logX_pos h
  have : 0 ≤ log (P.ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast h.2.2.2.2.2.1)
  positivity

/-- `κ` is monotone in the exponent `C` of `ε`. -/
lemma kappa_mono {C C' : ℝ} {P : Par} (h : Basic P) (hC : 0 ≤ C) (hCC : C ≤ C') :
    kappa C P ≤ kappa C' P := by
  unfold kappa
  apply Real.sqrt_le_sqrt
  rw [kappaSq_eq h, kappaSq_eq h]
  nlinarith [logX_pos h]

lemma kappa_nonneg (C : ℝ) (P : Par) : 0 ≤ kappa C P := Real.sqrt_nonneg _

lemma kappa_pos {C : ℝ} {P : Par} (h : Basic P) (hC : 0 < C) : 0 < kappa C P := by
  unfold kappa
  apply Real.sqrt_pos.2
  rw [kappaSq_eq h]
  have := logX_pos h
  have : 0 ≤ log (P.ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast h.2.2.2.2.2.1)
  positivity

/-! ## Conductors -/

/-- A parameter set over the conductor `c`: `c ≥ 3`, `N = φ(c)`, and the standing hypotheses. -/
def Cond (c : ℕ) (P : Par) : Prop := 3 ≤ c ∧ P.N = Nat.totient c ∧ Basic P

/-- For `c ≥ 3` the degree `N = φ(c)` is at least `2` (it is even and positive). -/
lemma two_le_totient {c : ℕ} (hc : 3 ≤ c) : 2 ≤ Nat.totient c := by
  have he : Even (Nat.totient c) := Nat.totient_even (by omega)
  have hp : 0 < Nat.totient c := Nat.totient_pos.2 (by omega)
  obtain ⟨t, ht⟩ := he; omega

/-- `n = N d ≥ 2` follows from `c ≥ 3` and `d ≥ 1`. -/
lemma two_le_n {c : ℕ} (hc : 3 ≤ c) {P : Par} (hN : P.N = Nat.totient c) (hd : 1 ≤ P.d) :
    2 ≤ P.n := by
  have := two_le_totient hc
  unfold Par.n; rw [hN]; nlinarith

/-- Theorem 1 is the case `c = 2N` of Theorem 5: for `N = 2^a` with `a ≥ 1` the polynomial
`x^N + 1` is the cyclotomic polynomial of conductor `c = 2N` and `φ(2N) = N`. -/
lemma totient_two_pow (a : ℕ) : Nat.totient (2 ^ (a + 1)) = 2 ^ a := by
  rw [Nat.totient_prime_pow_succ Nat.prime_two]; simp [pow_succ]

lemma conductor_of_pow_two {a : ℕ} (ha : 1 ≤ a) : 3 ≤ 2 * 2 ^ a ∧ Nat.totient (2 * 2 ^ a) = 2 ^ a := by
  refine ⟨?_, ?_⟩
  · have : 2 ≤ 2 ^ a := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
    omega
  · rw [← pow_succ']; exact totient_two_pow a

/-! ## Step 8: the iteration -/

/-- Error width of step 6: `s(ϱ) = d_0/(C_1 n^{1/2} κ)` with `d_0 = α/(√2 ϱ)`. -/
noncomputable def sw (C1 κ : ℝ) (P : Par) (ϱ : ℝ) : ℝ :=
  P.α / (sqrt 2 * ϱ * C1 * sqrt P.n * κ)

/-- Contraction condition of step 8 for all radii `r_i`, with `ϱ_i = r_i/q`:
`1/s(ϱ_i) ≤ r_i/√2`. -/
def RoundOK (C1 κ : ℝ) (P : Par) : Prop :=
  ∀ r : ℝ, 0 < r → 1 / sw C1 κ P (r / P.q) ≤ r / sqrt 2

lemma inv_sw {C1 κ : ℝ} {P : Par} (ϱ : ℝ) (hα : 0 < P.α) :
    1 / sw C1 κ P ϱ = sqrt 2 * ϱ * C1 * sqrt P.n * κ / P.α := by
  unfold sw; rw [one_div_div]

/-- Step 8: `1/s(ϱ_i) = √2 C_1 n^{1/2} κ r_i/(α q)`. -/
lemma inv_sw_radius {C1 κ : ℝ} {P : Par} (hα : 0 < P.α) (hq : 2 ≤ P.q) (r : ℝ) :
    1 / sw C1 κ P (r / P.q) = sqrt 2 * C1 * sqrt P.n * κ * r / (P.α * P.q) := by
  rw [inv_sw _ hα]
  have : (P.q : ℝ) ≠ 0 := by positivity
  field_simp

/-- Step 8: `αq ≥ 2 C_1 n^{1/2} κ` gives `1/s(ϱ_i) ≤ r_i/√2`, i.e. the radii contract by `√2`. -/
lemma roundOK_of_cond {C1 κ : ℝ} {P : Par} (hα : 0 < P.α) (hq : 2 ≤ P.q) (hC1 : 0 ≤ C1)
    (hκ : 0 ≤ κ) (h : 2 * C1 * sqrt P.n * κ ≤ P.α * P.q) : RoundOK C1 κ P := by
  intro r hr
  rw [inv_sw_radius hα hq]
  have hq' : (0 : ℝ) < P.α * P.q := by positivity
  have h2 : sqrt 2 * sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h2p : 0 < sqrt 2 := by positivity
  rw [div_le_div_iff₀ hq' h2p]
  have : 0 ≤ C1 * sqrt P.n * κ := by positivity
  have e : sqrt 2 * C1 * sqrt P.n * κ * r * sqrt 2 = (sqrt 2 * sqrt 2) * (C1 * sqrt P.n * κ * r) := by ring
  rw [e, h2]
  nlinarith [mul_le_mul_of_nonneg_left h hr.le]

/-- Final round of step 8: `√(2n)/s(ϱ) = 2 C_1 n κ ϱ/α`. -/
lemma final_norm {C1 κ : ℝ} {P : Par} (hα : 0 < P.α) (ϱ : ℝ) :
    sqrt (2 * P.n) * (1 / sw C1 κ P ϱ) = 2 * C1 * P.n * κ * ϱ / P.α := by
  rw [inv_sw ϱ hα, Real.sqrt_mul (by norm_num)]
  have h2 : sqrt 2 * sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hn : sqrt (P.n : ℝ) * sqrt P.n = P.n := Real.mul_self_sqrt (by positivity)
  field_simp
  have h2' : sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn' : sqrt (P.n : ℝ) ^ 2 = P.n := Real.sq_sqrt (by positivity)
  rw [h2', hn']; ring

/-- Number of rounds: radii contracting by `1/√2` in each round satisfy `r_i ≤ r_0 2^{-i/2}`. -/
lemma radius_decay {r : ℕ → ℝ} {r0 : ℝ} (h0 : r 0 ≤ r0) (hr : ∀ i, r (i + 1) ≤ r i / sqrt 2)
    (hpos : ∀ i, 0 ≤ r i) (i : ℕ) : r i ≤ r0 / (sqrt 2) ^ i := by
  induction i with
  | zero => simpa using h0
  | succ i ih =>
    have h2 : 0 < sqrt 2 := by positivity
    calc r (i + 1) ≤ r i / sqrt 2 := hr i
      _ ≤ (r0 / sqrt 2 ^ i) / sqrt 2 := by gcongr
      _ = r0 / sqrt 2 ^ (i + 1) := by rw [pow_succ]; field_simp


/-! ## Corollaries 4 and 6: the spherical noise factor -/

/-- `m_1 = m + ln(2/δ)`. -/
noncomputable def m1 (P : Par) : ℝ := P.m + log (2 / P.δ)

/-- The spherical noise factor `(m_1 N)^{1/4} δ^{-1/2}`. -/
noncomputable def sph (P : Par) : ℝ := (m1 P * P.N) ^ ((1 : ℝ) / 4) * P.δ ^ (-(1 : ℝ) / 2)

/-- The parameters with `α` replaced by `α' = α/(spherical factor)`. -/
noncomputable def sphPar (P : Par) : Par := { P with α := P.α / sph P }

lemma log_two_div_delta {δ : ℝ} (h0 : 0 < δ) (h1 : δ ≤ 1) : log 2 ≤ log (2 / δ) := by
  apply Real.log_le_log (by norm_num)
  rw [le_div_iff₀ h0]; linarith

lemma m1_ge_one {P : Par} (h : Basic P) : 1 ≤ m1 P := by
  obtain ⟨hd, hdk, hm, hq, hn, hl, ha0, ha1, hδ0, hδ1⟩ := h
  have := log_two_div_delta hδ0 hδ1
  have := Real.log_two_gt_d9
  have hm' : (1 : ℝ) ≤ P.m := by exact_mod_cast hm
  unfold m1; linarith

lemma sph_ge_one {P : Par} (h : Basic P) (hN : 1 ≤ P.N) : 1 ≤ sph P := by
  have hm1 := m1_ge_one h
  have hN' : (1 : ℝ) ≤ P.N := by exact_mod_cast hN
  have h1 : 1 ≤ (m1 P * P.N) ^ ((1 : ℝ) / 4) :=
    Real.one_le_rpow (by nlinarith) (by norm_num)
  have h2 : 1 ≤ P.δ ^ (-(1 : ℝ) / 2) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos h.2.2.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.2 (by norm_num)
  unfold sph; nlinarith

lemma sph_pos {P : Par} (h : Basic P) (hN : 1 ≤ P.N) : 0 < sph P :=
  lt_of_lt_of_le one_pos (sph_ge_one h hN)

lemma sphPar_basic {P : Par} (h : Basic P) (hN : 1 ≤ P.N) : Basic (sphPar P) := by
  obtain ⟨hd, hdk, hm, hq, hn, hl, ha0, ha1, hδ0, hδ1⟩ := h
  have hs := sph_ge_one ⟨hd, hdk, hm, hq, hn, hl, ha0, ha1, hδ0, hδ1⟩ hN
  refine ⟨hd, hdk, hm, hq, hn, hl, ?_, ?_, hδ0, hδ1⟩
  · show 0 < P.α / sph P; exact div_pos ha0 (by linarith)
  · show P.α / sph P < 1
    rw [div_lt_one (by linarith)]; linarith

/-- `α' q = αq/(spherical factor)`, so the hypothesis of Corollary 4 is the hypothesis of
Theorem 1 for `α'`. -/
lemma sphPar_alpha_q (P : Par) : (sphPar P).α * (sphPar P).q = P.α * P.q / sph P := by
  show P.α / sph P * P.q = _; ring

/-- The factor of Theorem 1 for `α'` is the factor of Corollary 4: `C n κ/α' = (C n κ/α) · sph`. -/
lemma sphPar_factor (C κ : ℝ) (P : Par) :
    C * (sphPar P).n * κ / (sphPar P).α = C * P.n * κ / P.α * sph P := by
  show C * (P.N * P.d : ℕ) * κ / (P.α / sph P) = _
  unfold Par.n; rw [div_div_eq_mul_div]; ring

/-- Quantity `ln(2/α') = ln(2/α) + ln(sph)`. -/
lemma log_sph_alpha {P : Par} (h : Basic P) (hN : 1 ≤ P.N) :
    log (2 / (sphPar P).α) = log (2 / P.α) + log (sph P) := by
  have hs := sph_pos h hN
  show log (2 / (P.α / sph P)) = _
  rw [show 2 / (P.α / sph P) = 2 / P.α * sph P by field_simp, Real.log_mul (by have := h.2.2.2.2.2.2.1; positivity) hs.ne']

lemma X_sphPar {P : Par} (h : Basic P) (hN : 1 ≤ P.N) :
    X (sphPar P) = X P * (1 + log (sph P) / log (2 / P.α)) := by
  have hL : 0 < log (2 / P.α) := by
    have := (basic_X_gt h)
    have hL : log 2 < log (2 / P.α) := by
      apply Real.log_lt_log (by norm_num)
      rw [lt_div_iff₀ h.2.2.2.2.2.2.1]; nlinarith [h.2.2.2.2.2.2.2.1]
    linarith [Real.log_two_gt_d9]
  unfold X
  have e := log_sph_alpha h hN
  have hn : (sphPar P).n = P.n := rfl
  have hm : (sphPar P).m = P.m := rfl
  have hd : (sphPar P).δ = P.δ := rfl
  rw [hn, hm, hd, e]
  field_simp


/-- `m_1 N ≤ 5 X` and `1/δ ≤ 2 X`, the two size bounds behind the absorption of `ε` in `C`. -/
lemma size_bounds {P : Par} (h : Basic P) (hN : 1 ≤ P.N) :
    m1 P * P.N ≤ 5 * X P ∧ 1 / P.δ ≤ 2 * X P := by
  obtain ⟨hd, hdk, hm, hq, hn, hl, ha0, ha1, hδ0, hδ1⟩ := h
  have hB : Basic P := ⟨hd, hdk, hm, hq, hn, hl, ha0, ha1, hδ0, hδ1⟩
  have hL : log 2 < log (2 / P.α) := by
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ ha0]; nlinarith
  have hl2 := Real.log_two_gt_d9
  have hm' : (1 : ℝ) ≤ P.m := by exact_mod_cast hm
  have hN' : (P.N : ℝ) ≤ P.n := by
    unfold Par.n; push_cast
    have : (1:ℝ) ≤ P.d := by exact_mod_cast hd
    nlinarith [(by positivity : (0:ℝ) ≤ P.N)]
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ P.n := by linarith
  have hlog : log (2 / P.δ) ≤ 2 / P.δ := by
    have := Real.log_le_sub_one_of_pos (show 0 < 2 / P.δ by positivity); linarith
  -- X * δ = n m L
  have hXd : X P * P.δ = P.n * P.m * log (2 / P.α) := by
    unfold X; field_simp
  have hnm : (1:ℝ) ≤ P.n * P.m := by nlinarith
  have hm1 : m1 P ≤ 3 * P.m / P.δ := by
    unfold m1
    have : (P.m : ℝ) ≤ P.m / P.δ := by rw [le_div_iff₀ hδ0]; nlinarith
    have h2 : 2 / P.δ ≤ 2 * P.m / P.δ := by gcongr; linarith
    have h3 : 3 * P.m / P.δ = P.m / P.δ + 2 * P.m / P.δ := by ring
    linarith
  constructor
  · have h1 : m1 P * P.N ≤ 3 * P.m / P.δ * P.n := by
      have := m1_ge_one hB
      calc m1 P * P.N ≤ m1 P * P.n := by nlinarith
        _ ≤ 3 * P.m / P.δ * P.n := by gcongr
    have h2 : 3 * P.m / P.δ * P.n ≤ 5 * X P := by
      have : 3 * P.m / P.δ * P.n = 3 * (P.n * P.m) / P.δ := by ring
      rw [this, div_le_iff₀ hδ0]
      nlinarith [mul_le_mul_of_nonneg_left hL.le (by positivity : (0:ℝ) ≤ P.n * P.m)]
    linarith
  · rw [div_le_iff₀ hδ0]
    nlinarith [mul_le_mul_of_nonneg_left hL.le (by positivity : (0:ℝ) ≤ P.n * P.m)]

/-- `ln(sph) ≤ 4 ln X`. -/
lemma log_sph_le {P : Par} (h : Basic P) (hN : 1 ≤ P.N) : log (sph P) ≤ 4 * log (X P) := by
  obtain ⟨hb1, hb2⟩ := size_bounds h hN
  obtain ⟨hX1, hX2⟩ := basic_X_gt h
  have hδ0 := h.2.2.2.2.2.2.2.2.1
  have hm1 := m1_ge_one h
  have hN' : (1 : ℝ) ≤ P.N := by exact_mod_cast hN
  have hX0 : 0 < X P := by linarith
  have hy : 0.27 ≤ log (X P) := by
    have := Real.one_sub_inv_le_log_of_pos hX0
    have h2 : (1:ℝ) - (X P)⁻¹ ≥ 1 - (1.386)⁻¹ := by
      have : (1.386:ℝ) ≤ X P := by linarith [Real.log_two_gt_d9]
      have := inv_anti₀ (by norm_num) this
      linarith
    norm_num at h2; linarith
  have hlog5 : log 5 < 1.64 := by
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h54 : log 5 = log 4 + log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num)
    have := Real.log_two_lt_d9
    norm_num at *
    linarith
  have hlog2 := Real.log_two_lt_d9
  have hA : log (m1 P * P.N) ≤ log 5 + log (X P) := by
    rw [← Real.log_mul (by norm_num) hX0.ne']
    exact Real.log_le_log (by positivity) hb1
  have hB : log (1 / P.δ) ≤ log 2 + log (X P) := by
    rw [← Real.log_mul (by norm_num) hX0.ne']
    exact Real.log_le_log (by positivity) hb2
  unfold sph
  rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
    Real.log_rpow hδ0]
  have : log P.δ = - log (1 / P.δ) := by rw [one_div, Real.log_inv]; ring
  rw [this]
  nlinarith


/-- `ln X(α') ≤ 7 ln X(α)`: replacing `α` by `α'` only changes `ε` by a polynomial factor. -/
lemma logX_sph_le {P : Par} (h : Basic P) (hN : 1 ≤ P.N) : log (X (sphPar P)) ≤ 7 * log (X P) := by
  have hX := basic_X_gt h
  have hX0 : 0 < X P := by linarith [hX.2]
  have hL : log 2 < log (2 / P.α) := by
    apply Real.log_lt_log (by norm_num)
    rw [lt_div_iff₀ h.2.2.2.2.2.2.1]; nlinarith [h.2.2.2.2.2.2.2.1]
  have hl2 := Real.log_two_gt_d9
  have hs := sph_ge_one h hN
  have hls : 0 ≤ log (sph P) := Real.log_nonneg hs
  have hLs := log_sph_le h hN
  have hy := logX_pos h
  have hLp : 0 < log (2 / P.α) := by linarith
  have hq0 : 0 < 1 + log (sph P) / log (2 / P.α) :=
    add_pos_of_pos_of_nonneg one_pos (div_nonneg hls hLp.le)
  rw [X_sphPar h hN, Real.log_mul hX0.ne' hq0.ne']
  have h1 : log (1 + log (sph P) / log (2 / P.α)) ≤ log (sph P) / log (2 / P.α) := by
    have := Real.log_le_sub_one_of_pos hq0
    linarith
  have h2 : log (sph P) / log (2 / P.α) ≤ 6 * log (X P) := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  linarith

lemma kappaSq_sph_le {C : ℝ} {P : Par} (h : Basic P) (hN : 1 ≤ P.N) (hC : 0 ≤ C) :
    kappaSq C (sphPar P) ≤ 9 * kappaSq C P := by
  have hB := sphPar_basic h hN
  rw [kappaSq_eq hB, kappaSq_eq h]
  have := logX_sph_le h hN
  have hl : 0 ≤ log (P.ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast h.2.2.2.2.2.1)
  have e : (sphPar P).ℓ = P.ℓ := rfl
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left this hC, mul_nonneg hC (logX_pos h).le]

/-- `κ(α') ≤ 3 κ(α)`. -/
lemma kappa_sph_le {C : ℝ} {P : Par} (h : Basic P) (hN : 1 ≤ P.N) (hC : 0 ≤ C) :
    kappa C (sphPar P) ≤ 3 * kappa C P := by
  unfold kappa
  have := kappaSq_sph_le h hN hC
  calc sqrt (kappaSq C (sphPar P)) ≤ sqrt (9 * kappaSq C P) := Real.sqrt_le_sqrt this
    _ = 3 * sqrt (kappaSq C P) := by
      rw [Real.sqrt_mul (by norm_num), show (9:ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-! ### Corollary 4: the statistical distance step -/

/-- `m'' = ⌈32 e^{2π} ln(10/δ)⌉` of Lemma 2. -/
noncomputable def mpp (δ : ℝ) : ℕ := ⌈32 * exp (2 * π) * log (10 / δ)⌉₊

/-- `m' = m + m'' ≤ 2·10^5 · m_1` (`m' ≤ C m_1` in the proof of Corollary 4). -/
lemma mprime_le {m : ℕ} {δ : ℝ} (hm : 1 ≤ m) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    ((m + mpp δ : ℕ) : ℝ) ≤ 200000 * (m + log (2 / δ)) := by
  have hl2 := Real.log_two_gt_d9
  have hlt := log_two_div_delta hδ0 hδ1
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have he : exp (2 * π) ≤ 1100 := by
    have h7 : exp (2 * π) ≤ exp 7 := Real.exp_le_exp.2 (by linarith [Real.pi_lt_d2])
    have : exp 7 = exp 1 ^ 7 := by rw [← Real.exp_nat_mul]; norm_num
    have he1 := Real.exp_one_lt_d9
    have : exp 1 ^ 7 ≤ 2.7182818286 ^ 7 := by gcongr
    nlinarith [this]
  have hl5 : log 5 < 1.64 := by
    have h4 : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h54 : log 5 = log 4 + log (5 / 4) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5 / 4 by norm_num)
    have := Real.log_two_lt_d9
    norm_num at *
    linarith
  have h10 : log (10 / δ) = log 5 + log (2 / δ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]; congr 1; field_simp; norm_num
  have hpos : 0 ≤ log (10 / δ) := by rw [h10]; have := Real.log_pos (show (1:ℝ) < 5 by norm_num); linarith
  have hcl : (mpp δ : ℝ) ≤ 32 * exp (2 * π) * log (10 / δ) + 1 := by
    unfold mpp; exact (Nat.ceil_lt_add_one (by positivity)).le
  have hb : 32 * exp (2 * π) * log (10 / δ) ≤ 35200 * log (10 / δ) := by
    nlinarith
  have : log (10 / δ) ≤ 3.4 * log (2 / δ) := by rw [h10]; linarith
  push_cast
  nlinarith

/-- Step of the proof of Corollary 4: with `ρ = δ/(50 (m'N)^{1/2})`, `x = 1 - 1/(1+ρ) ≤ ρ`, the
divergence `m'N x²/2 ≤ m'N ρ²/2`, so Pinsker's bound `(KL/2)^{1/2}` is at most
`ρ (m'N)^{1/2}/2 = δ/100`. -/
lemma cor4_sd_le {Y δ ρ : ℝ} (hY : 0 < Y) (hδ : 0 ≤ δ) (hρ : ρ = δ / (50 * sqrt Y)) :
    sqrt (Y * (1 - 1 / (1 + ρ)) ^ 2 / 2 / 2) ≤ δ / 100 := by
  have hρ0 : 0 ≤ ρ := by rw [hρ]; positivity
  have hx0 : 0 ≤ 1 - 1 / (1 + ρ) := by
    rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have hx : 1 - 1 / (1 + ρ) ≤ ρ := by
    have : 1 - 1 / (1 + ρ) = ρ / (1 + ρ) := by field_simp; ring
    rw [this, div_le_iff₀ (by linarith)]; nlinarith
  have hs : sqrt Y ^ 2 = Y := Real.sq_sqrt hY.le
  have hs0 : sqrt Y ≠ 0 := (Real.sqrt_pos.2 hY).ne'
  have : Y * (1 - 1 / (1 + ρ)) ^ 2 / 2 / 2 ≤ (δ / 100) ^ 2 := by
    have h1 : (1 - 1 / (1 + ρ)) ^ 2 ≤ ρ ^ 2 := by gcongr
    have e : Y * ρ ^ 2 / 2 / 2 = (δ / 100) ^ 2 := by
      rw [hρ, div_pow, mul_pow, hs]; field_simp; ring
    nlinarith [mul_le_mul_of_nonneg_left h1 hY.le]
  calc sqrt _ ≤ sqrt ((δ / 100) ^ 2) := Real.sqrt_le_sqrt this
    _ = δ / 100 := Real.sqrt_sq (by positivity)

/-- Lemma 2(a) at the perturbed rates: `0.9 δ - δ/100 = 0.89 δ`. -/
lemma gap_089 (δ : ℝ) : 0.9 * δ - δ / 100 = 0.89 * δ := by ring

/-- Lemma 2 (a) transfers across statistical distance: if `a ≥ 0.9δ` for the base distribution
and the distance is at most `δ/100`, the acceptance probability is at least `0.89 δ`. -/
lemma accept_transfer {a a' δ : ℝ} (h : 0.9 * δ ≤ a) (hd : |a - a'| ≤ δ / 100) :
    0.89 * δ ≤ a' := by
  have := (abs_le.1 hd).2; linarith


/-! ## Statements: reductions as abstract predicates -/

/-- `Red c P F` abstractly: "there is a quantum algorithm that, given a solver with parameters `P`
over the conductor `c` and a module lattice of rank `d`, finds vectors approximating the
filtration by minima within the factor `F` times `η_ε(L')`" (Theorem 5(a) of the README).
A reduction within a factor also holds within any larger factor. -/
def MonoRed (Red : ℕ → Par → ℝ → Prop) : Prop :=
  ∀ c P F F', F ≤ F' → Red c P F → Red c P F'

/-- **Theorem 5(a)** (Theorem 1 for `c = 2N`): there is an absolute constant `C` such that, for
`αq ≥ C n^{1/2} κ`, the reduction holds within the factor `C n κ/α`. -/
def Thm5aStmt (Red : ℕ → Par → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c P, Cond c P →
    C * sqrt P.n * kappa C P ≤ P.α * P.q → Red c P (C * P.n * kappa C P / P.α)

/-- **Theorem 5(b)**: for a module lattice given by a Gram matrix and a solver with `k ≥ 4d`, the
conclusion of (a) holds with `4C` in place of `C` in the factor. -/
def Thm5bStmt (RedG : ℕ → Par → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c P, Cond c P → 4 * P.d ≤ P.k →
    C * sqrt P.n * kappa C P ≤ P.α * P.q → RedG c P (4 * C * P.n * kappa C P / P.α)

/-- **Corollary 6** (Corollary 4 for `c = 2N`): `RedS` is the reduction from a `δ`-solver for
spherical noise.  The factor is multiplied by `(m_1 N)^{1/4} δ^{-1/2}` and `αq` must be larger by
the same factor. -/
def Cor6Stmt (RedS : ℕ → Par → ℝ → Prop) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ c P, Cond c P →
    C * sqrt P.n * kappa C P * sph P ≤ P.α * P.q →
      RedS c P (C * P.n * kappa C P / P.α * sph P)

/-! ## Hypotheses: the steps of the proofs that are not arithmetic -/

/-- Steps 1 to 7 of the proof of Theorem 5(a) (the proof of [1, Proposition 22.2] with the
module-lattice changes), packaged as: if the radii contract by `√2` per round (`RoundOK`, the
condition checked in step 8), the final vectors have norm at most `√(2n)/s(ϱ)` times `ϱ`, for the
error width `s(ϱ) = d_0/(C_1 n^{1/2} κ)`, `κ` computed with the exponent `C_e` of `ε`.  It is a
result of [1] and of the proof of Theorem 1, taken as a hypothesis. -/
def IterCore (Red : ℕ → Par → ℝ → Prop) (C1 Ce : ℝ) : Prop :=
  ∀ c P, Cond c P → RoundOK C1 (kappa Ce P) P →
    Red c P (sqrt (2 * P.n) * (1 / sw C1 (kappa Ce P) P 1))

/-- Proof of Corollary 4 / 6: Theorem 5 run with noise rate `α' = α/((m_1N)^{1/4}δ^{-1/2})`
(offsets of size `ρ^{1/2}`, `ε` smaller by a polynomial factor) gives the reduction from a
spherical solver at rate `α`.  It uses Lemma 2(a) at the perturbed rates (`gap_089`,
`cor4_sd_le`, `accept_transfer`), Pinsker's inequality and the Gaussian divergence. -/
def SphereRescale (Red RedS : ℕ → Par → ℝ → Prop) : Prop :=
  ∀ c P F, Cond c P → Red c (sphPar P) F → RedS c P F

/-- The parameters of the lattice `Λ^4` of rank `4d` of Theorem 5(b), with bit length `ℓ'`. -/
def par4 (P : Par) (ℓ' : ℕ) : Par := { P with d := 4 * P.d, ℓ := ℓ' }

/-- Theorem 5(b), Lemma 25 of the companion work on cyclotomic conductors: a module lattice
given by a Gram matrix is isometric to a summand of a module lattice `Λ^4` with a rational
orthogonal `ζ`, of bit length `ℓ' = lp P` with `ln ℓ' ≤ c_0 ln ℓ`; the output for `Λ^4` projects
to the vectors for `Λ`.  Taken as a hypothesis. -/
def Lemma25Transfer (Red RedG : ℕ → Par → ℝ → Prop) (lp : Par → ℕ) : Prop :=
  ∀ c P F, Cond c P → 4 * P.d ≤ P.k → Red c (par4 P (lp P)) F → RedG c P F

/-- The bit length of `Λ^4` is polynomial in that of `Λ`. -/
def LpPoly (lp : Par → ℕ) (c0 : ℝ) : Prop :=
  ∀ P, Basic P → 1 ≤ lp P ∧ log (lp P) ≤ c0 * log P.ℓ

/-! ## Theorem 5(a) -/

/-- Step 8 turned into Theorem 5(a): from the iteration hypothesis, with `C = max(2C_1, C_e)`. -/
theorem thm5a_of_core {Red : ℕ → Par → ℝ → Prop} {C1 Ce : ℝ} (hm : MonoRed Red)
    (hC1 : 0 < C1) (hCe : 0 < Ce) (H : IterCore Red C1 Ce) : Thm5aStmt Red := by
  refine ⟨max (2 * C1) Ce, lt_max_of_lt_left (by positivity), ?_⟩
  intro c P hc hhyp
  obtain ⟨hc3, hN, hb⟩ := hc
  set C := max (2 * C1) Ce with hCdef
  have hCe' : Ce ≤ C := le_max_right _ _
  have hC1' : 2 * C1 ≤ C := le_max_left _ _
  have hκ : kappa Ce P ≤ kappa C P := kappa_mono hb hCe.le hCe'
  have hκ0 := kappa_nonneg Ce P
  have hsn : 0 ≤ sqrt (P.n : ℝ) := Real.sqrt_nonneg _
  have hcond : 2 * C1 * sqrt P.n * kappa Ce P ≤ P.α * P.q := by
    calc 2 * C1 * sqrt P.n * kappa Ce P ≤ C * sqrt P.n * kappa C P := by
          gcongr
      _ ≤ _ := hhyp
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq : 2 ≤ P.q := hb.2.2.2.1
  have hR := roundOK_of_cond hα hq hC1.le hκ0 hcond
  have h := H c P ⟨hc3, hN, hb⟩ hR
  refine hm c P _ _ ?_ h
  rw [final_norm hα 1]
  have hn0 : (0:ℝ) ≤ P.n := by positivity
  rw [div_le_div_iff_of_pos_right hα]
  calc 2 * C1 * P.n * kappa Ce P * 1 ≤ C * P.n * kappa C P := by
        have : 2 * C1 * kappa Ce P ≤ C * kappa C P := by gcongr
        nlinarith [mul_le_mul_of_nonneg_left this hn0]

/-! ## Theorem 5(b) -/

lemma par4_basic {c : ℕ} {P : Par} {ℓ' : ℕ} (h : Cond c P) (hk : 4 * P.d ≤ P.k) (hl : 1 ≤ ℓ') :
    Cond c (par4 P ℓ') := by
  obtain ⟨hc, hN, hb⟩ := h
  obtain ⟨hd, hdk, hm, hq, hn, hl0, ha0, ha1, hδ0, hδ1⟩ := hb
  refine ⟨hc, hN, ?_, hk, hm, hq, ?_, hl, ha0, ha1, hδ0, hδ1⟩
  · show 1 ≤ 4 * P.d; omega
  · show 2 ≤ P.N * (4 * P.d)
    unfold Par.n at hn; nlinarith

lemma X_par4 {P : Par} (ℓ' : ℕ) : X (par4 P ℓ') = 4 * X P := by
  unfold X par4 Par.n; push_cast; ring

lemma logX_ge {P : Par} (h : Basic P) : 0.278 ≤ log (X P) := by
  obtain ⟨hX1, hX2⟩ := basic_X_gt h
  have hX0 : 0 < X P := by linarith
  have := Real.one_sub_inv_le_log_of_pos hX0
  have h2 : (1:ℝ) - (X P)⁻¹ ≥ 1 - (1.386)⁻¹ := by
    have : (1.386:ℝ) ≤ X P := by linarith [Real.log_two_gt_d9]
    have := inv_anti₀ (by norm_num) this
    linarith
  norm_num at h2; linarith

/-- `κ'² ≤ 6 C ln X + ln ℓ'` for the lattice `Λ^4`, as `ln(4X) = ln 4 + ln X ≤ 6 ln X`. -/
lemma kappaSq_par4 {C : ℝ} {P : Par} {ℓ' : ℕ} (h : Basic P) (h4 : Basic (par4 P ℓ'))
    (hC : 0 ≤ C) : kappaSq C (par4 P ℓ') ≤ 6 * C * log (X P) + log ℓ' := by
  rw [kappaSq_eq h4, X_par4]
  have hX0 : 0 < X P := by linarith [(basic_X_gt h).2]
  rw [Real.log_mul (by norm_num) hX0.ne']
  have h4' : log 4 ≤ 1.39 := by
    have : log 4 = 2 * log 2 := by
      rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    linarith [Real.log_two_lt_d9]
  have := logX_ge h
  have e : (par4 P ℓ').ℓ = ℓ' := rfl
  rw [e]
  nlinarith [mul_le_mul_of_nonneg_left (show log 4 ≤ 5 * log (X P) by linarith) hC]

/-- Comparison of `κ` for `Λ^4` and `Λ`: `κ'² ≤ c_0 κ²` when `C ≥ 6 C'`, `ln ℓ' ≤ c_0 ln ℓ`. -/
lemma kappaSq_par4_le {C C' c0 : ℝ} {P : Par} {ℓ' : ℕ} (h : Basic P) (h4 : Basic (par4 P ℓ'))
    (hC' : 0 ≤ C') (hCC : 6 * C' ≤ C) (hc0 : 1 ≤ c0) (hl : log ℓ' ≤ c0 * log P.ℓ) :
    kappaSq C' (par4 P ℓ') ≤ c0 * kappaSq C P := by
  have := kappaSq_par4 (C := C') h h4 hC'
  rw [kappaSq_eq h]
  have hy := logX_pos h
  have hl0 : 0 ≤ log (P.ℓ : ℝ) := Real.log_nonneg (by exact_mod_cast h.2.2.2.2.2.1)
  nlinarith [mul_le_mul_of_nonneg_right hCC hy.le, mul_nonneg (by linarith : 0 ≤ c0 - 1) (mul_nonneg (by linarith : 0 ≤ C) hy.le)]

/-- Theorem 5(b) from 5(a) and the transfer of Lemma 25.  `C = (6 + 2 c_0^{1/2}) C'`. -/
theorem thm5b_of_a {Red RedG : ℕ → Par → ℝ → Prop} {lp : Par → ℕ} {c0 : ℝ}
    (hm : MonoRed Red) (hc0 : 1 ≤ c0) (hlp : LpPoly lp c0) (hT : Lemma25Transfer Red RedG lp)
    (h5 : Thm5aStmt Red) : Thm5bStmt RedG := by
  obtain ⟨C', hC'0, hC'⟩ := h5
  have hs0 : 1 ≤ sqrt c0 := by rw [Real.one_le_sqrt]; exact hc0
  set C := (6 + 2 * sqrt c0) * C' with hCdef
  have hCC : 6 * C' ≤ C := by rw [hCdef]; nlinarith [Real.sqrt_nonneg c0]
  have hCs : 2 * sqrt c0 * C' ≤ C := by rw [hCdef]; nlinarith
  have hC0 : 0 < C := by rw [hCdef]; positivity
  refine ⟨C, hC0, ?_⟩
  intro c P hc hk hhyp
  have hb := hc.2.2
  obtain ⟨hlp1, hlp2⟩ := hlp P hc.2.2
  have hc4 := par4_basic hc hk hlp1
  have hb4 := hc4.2.2
  apply hT c P _ hc hk
  have hq : (par4 P (lp P)).α * (par4 P (lp P)).q = P.α * P.q := rfl
  have hsq := kappaSq_par4_le (C := C) hb hb4 hC'0.le hCC hc0 hlp2
  have hκ : kappa C' (par4 P (lp P)) ≤ sqrt c0 * kappa C P := by
    unfold kappa
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt hsq
  have hκ0 := kappa_nonneg C P
  have hn4 : ((par4 P (lp P)).n : ℝ) = 4 * P.n := by
    unfold Par.n par4; push_cast; ring
  have hsn : sqrt ((par4 P (lp P)).n : ℝ) = 2 * sqrt P.n := by
    rw [hn4, Real.sqrt_mul (by norm_num), show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsn0 := Real.sqrt_nonneg (P.n : ℝ)
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  refine hm c _ _ _ ?_ (hC' c (par4 P (lp P)) hc4 ?_)
  · -- the factor
    show C' * ((par4 P (lp P)).n : ℝ) * kappa C' (par4 P (lp P)) / P.α ≤ 4 * C * P.n * kappa C P / P.α
    rw [hn4]
    apply div_le_div_of_nonneg_right _ hα.le
    have h1 : C' * kappa C' (par4 P (lp P)) ≤ C * kappa C P := by
      calc C' * kappa C' (par4 P (lp P)) ≤ C' * (sqrt c0 * kappa C P) := by gcongr
        _ ≤ C * kappa C P := by nlinarith [mul_le_mul_of_nonneg_right hCs hκ0]
    have hn0 : (0:ℝ) ≤ P.n := by positivity
    nlinarith [mul_le_mul_of_nonneg_left h1 hn0]
  · -- the hypothesis
    rw [hq, hsn]
    calc C' * (2 * sqrt P.n) * kappa C' (par4 P (lp P)) ≤ C' * (2 * sqrt P.n) * (sqrt c0 * kappa C P) := by gcongr
      _ = (2 * sqrt c0 * C') * (sqrt P.n * kappa C P) := by ring
      _ ≤ C * (sqrt P.n * kappa C P) := by gcongr
      _ = C * sqrt P.n * kappa C P := by ring
      _ ≤ _ := hhyp


/-! ## Corollary 6 (and Corollary 4) -/

/-- Corollary 6 from Theorem 5(a) and the rescaling hypothesis: with `C = 3 C'` the hypothesis
`α q ≥ C n^{1/2} κ (m_1N)^{1/4}δ^{-1/2}` is `α' q ≥ C' n^{1/2} κ(α')` since `κ(α') ≤ 3κ(α)`, and the
factor `C' n κ(α')/α'` is at most `(C n κ/α)(m_1N)^{1/4}δ^{-1/2}`. -/
theorem cor6_of_core {Red RedS : ℕ → Par → ℝ → Prop} (hm : MonoRed Red)
    (h5 : Thm5aStmt Red) (hS : SphereRescale Red RedS) : Cor6Stmt RedS := by
  obtain ⟨C', hC'0, hC'⟩ := h5
  refine ⟨3 * C', by positivity, ?_⟩
  intro c P hc hhyp
  have hb := hc.2.2
  have hN : 1 ≤ P.N := by
    have := two_le_totient hc.1; rw [hc.2.1]; omega
  have hsp := sph_pos hb hN
  have hbs := sphPar_basic hb hN
  have hcs : Cond c (sphPar P) := ⟨hc.1, hc.2.1, hbs⟩
  apply hS c P _ hc
  have hκ1 : kappa C' (sphPar P) ≤ 3 * kappa C' P := kappa_sph_le hb hN hC'0.le
  have hκ2 : kappa C' P ≤ kappa (3 * C') P := kappa_mono hb hC'0.le (by linarith)
  have hκ0 := kappa_nonneg C' P
  have hn0 : (0:ℝ) ≤ P.n := by positivity
  have hsn := Real.sqrt_nonneg (P.n : ℝ)
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  refine hm c _ _ _ ?_ (hC' c (sphPar P) hcs ?_)
  · rw [sphPar_factor]
    have h1 : C' * kappa C' (sphPar P) ≤ 3 * C' * kappa (3 * C') P := by nlinarith [mul_le_mul_of_nonneg_left hκ1 hC'0.le, mul_le_mul_of_nonneg_left hκ2 hC'0.le]
    have h2 : C' * P.n * kappa C' (sphPar P) / P.α * sph P ≤ 3 * C' * P.n * kappa (3 * C') P / P.α * sph P := by
      have : C' * P.n * kappa C' (sphPar P) ≤ 3 * C' * P.n * kappa (3 * C') P := by
        nlinarith [mul_le_mul_of_nonneg_left h1 hn0]
      gcongr
    exact h2
  · rw [sphPar_alpha_q, le_div_iff₀ hsp]
    show C' * sqrt (P.n : ℝ) * kappa C' (sphPar P) * sph P ≤ _
    calc C' * sqrt (P.n : ℝ) * kappa C' (sphPar P) * sph P
        ≤ C' * sqrt (P.n : ℝ) * (3 * kappa (3 * C') P) * sph P := by
          have : kappa C' (sphPar P) ≤ 3 * kappa (3 * C') P := by linarith
          gcongr
      _ = 3 * C' * sqrt (P.n : ℝ) * kappa (3 * C') P * sph P := by ring
      _ ≤ _ := hhyp

/-! ## Non-vacuity -/

/-- The parameters used in the non-vacuity statements: `c = 4`, `N = 2`, `d = m = 1`, `k = 4`,
`ℓ = 1`, `α = 1/2`, `δ = 1`, with the modulus `q` free. -/
noncomputable def exPar (q : ℕ) : Par := ⟨2, 1, 4, 1, q, 1, 1 / 2, 1⟩

lemma exPar_basic {q : ℕ} (hq : 2 ≤ q) : Cond 4 (exPar q) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · show 2 = Nat.totient 4
    decide
  · refine ⟨le_refl _, (by show 1 ≤ 4; norm_num), le_refl _, hq, ?_, le_refl _, ?_, ?_, ?_, ?_⟩
    · show 2 ≤ 2 * 1; norm_num
    · show (0:ℝ) < 1 / 2; norm_num
    · show (1:ℝ) / 2 < 1; norm_num
    · show (0:ℝ) < 1; norm_num
    · show (1:ℝ) ≤ 1; norm_num

/-- Non-vacuity of the hypothesis `αq ≥ C n^{1/2} κ` of Theorem 5: for every `C` and every
spherical factor there are parameters (conductor `4`) satisfying all hypotheses. -/
lemma hyps_satisfiable (C S : ℝ) :
    ∃ q : ℕ, Cond 4 (exPar q) ∧
      C * sqrt (exPar q).n * kappa C (exPar q) * S ≤ (exPar q).α * (exPar q).q := by
  set K := C * sqrt ((exPar 2).n : ℝ) * kappa C (exPar 2) * S with hK
  refine ⟨⌈2 * |K|⌉₊ + 2, exPar_basic (by omega), ?_⟩
  have hn : (exPar (⌈2 * |K|⌉₊ + 2)).n = (exPar 2).n := rfl
  have hk : kappa C (exPar (⌈2 * |K|⌉₊ + 2)) = kappa C (exPar 2) := rfl
  rw [hn, hk, ← hK]
  show K ≤ 1 / 2 * ((⌈2 * |K|⌉₊ + 2 : ℕ) : ℝ)
  push_cast
  have := Nat.le_ceil (2 * |K|)
  have := le_abs_self K
  linarith

/-- Theorem 5(a) is not trivially true: for the empty reduction it fails. -/
lemma thm5a_not_trivial : ¬ Thm5aStmt (fun _ _ _ => False) := by
  rintro ⟨C, hC, H⟩
  obtain ⟨q, hc, hq⟩ := hyps_satisfiable C 1
  rw [mul_one] at hq
  exact H 4 _ hc hq

/-- Theorem 5(b) is not trivially true. -/
lemma thm5b_not_trivial : ¬ Thm5bStmt (fun _ _ _ => False) := by
  rintro ⟨C, hC, H⟩
  obtain ⟨q, hc, hq⟩ := hyps_satisfiable C 1
  rw [mul_one] at hq
  have hk : 4 * (exPar q).d ≤ (exPar q).k := by
    show 4 * 1 ≤ 4
    norm_num
  exact H 4 _ hc hk hq

/-- Corollary 6 is not trivially true. -/
lemma cor6_not_trivial : ¬ Cor6Stmt (fun _ _ _ => False) := by
  rintro ⟨C, hC, H⟩
  obtain ⟨q, hc, hq⟩ := hyps_satisfiable C (sph (exPar 2))
  exact H 4 _ hc (by
    have : sph (exPar q) = sph (exPar 2) := rfl
    rw [this]; exact hq)

/-- The iteration hypothesis is consistent: it holds for the full reduction. -/
lemma iterCore_nonvac (C1 Ce : ℝ) : IterCore (fun _ _ _ => True) C1 Ce := fun _ _ _ _ => trivial

lemma monoRed_nonvac : MonoRed (fun _ _ _ => True) := fun _ _ _ _ _ _ => trivial

/-- The rescaling hypothesis is consistent: it holds for `RedS c P F := Red c (sphPar P) F`. -/
lemma sphereRescale_nonvac (Red : ℕ → Par → ℝ → Prop) :
    SphereRescale Red (fun c P F => Red c (sphPar P) F) := fun _ _ _ _ h => h

/-- The Lemma 25 hypothesis is consistent: it holds for `RedG c P F := Red c (par4 P ℓ) F`
with `lp P = ℓ` and `c_0 = 1`. -/
lemma lemma25_nonvac (Red : ℕ → Par → ℝ → Prop) :
    Lemma25Transfer Red (fun c P F => Red c (par4 P P.ℓ) F) (fun P => P.ℓ) ∧
      LpPoly (fun P => P.ℓ) 1 := by
  refine ⟨fun _ _ _ _ _ h => h, fun P hP => ⟨hP.2.2.2.2.2.1, by simp⟩⟩


#print axioms thm5a_of_core
#print axioms thm5b_of_a
#print axioms cor6_of_core
#print axioms thm5a_not_trivial
#print axioms thm5b_not_trivial
#print axioms cor6_not_trivial
#print axioms lemma25_nonvac

end MlweC
