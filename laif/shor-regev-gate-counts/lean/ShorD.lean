import Mathlib
import ShorB
/-! Corollary 4: network coding gap


Statements:
* `CodingGapReduction c F` : hypothesis (reduction of the shift-circuit argument to networks).
* `cor4_network_gap` : if the circuit sizes are `n (log n)^{1/2+o(1)}` and the reduction holds,
  then max degree `≤ c`, coding rate `1`, and the flow rate is `≤ (log n)^{-1/2+ε}` for every `ε>0`
  and large `n`; equivalently the ratio coding/flow is `≥ (log n)^{1/2-ε}` when the flow is positive.
* `cor4_content` : non-vacuity (an instance, and failure of the conclusion without the size bound).
-/
namespace ShorD

open Filter Real

/-- A family of networks with `n` source-sink pairs, with unit capacities: the maximum degree,
the rate of the best network code, the rate of the best fractional multicommodity flow, and the
size of the circuit from which the network arises. -/
structure NetFamily where
  maxDeg : ℕ → ℕ
  codingRate : ℕ → ℝ
  flowRate : ℕ → ℝ
  size : ℕ → ℝ

/-- `s(n) = n (log n)^{1/2+o(1)}`: for every `ε > 0`, `s(n) ≤ n (log n)^{1/2+ε}` for large `n`. -/
def SizeBound (s : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, s n ≤ n * (Real.log n) ^ (1 / 2 + ε)

/-- `r(n) ≤ (log n)^{-1/2+o(1)}`. -/
def FlowGapBound (r : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, r n ≤ (Real.log n) ^ (-1 / 2 + ε)

/-- Hypothesis (Corollary 4 of the written proof, following [7, Section 4] and the constructions
of [9, 10]): for the network `N_n` built from a circuit of size `size n` with fan-in and fan-out
at most `c` computing the shift function, the maximum degree is at most `c`, the coding rate is
`1`, and every fractional multicommodity flow has rate at most
`4 c · size n / (n · log_{2c} n)`. -/
def CodingGapReduction (c : ℕ) (F : NetFamily) : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    F.maxDeg n ≤ c ∧ F.codingRate n = 1 ∧
      F.flowRate n ≤ 4 * c * F.size n / (n * Real.logb (2 * c) n)

lemma eventually_log_rpow_ge (K ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, K ≤ (Real.log n) ^ ε :=
  ((tendsto_rpow_atTop hε).comp
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).eventually_ge_atTop K

lemma eventually_one_le_log : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1

/-- Pointwise arithmetic: the flow bound from the size bound. -/
lemma flow_step (c : ℕ) (hc : 2 ≤ c) (ε : ℝ) (n : ℕ) (hn : 2 ≤ n) (L : ℝ) (hL : L = Real.log n)
    (hL1 : 1 ≤ L) (size flow : ℝ)
    (hs : size ≤ n * L ^ (1 / 2 + ε / 2))
    (hK : 4 * c * Real.log (2 * c) ≤ L ^ (ε / 2))
    (hf : flow ≤ 4 * c * size / (n * Real.logb (2 * c) n)) :
    flow ≤ L ^ (-1 / 2 + ε) := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hc2 : (2 : ℝ) ≤ c := by exact_mod_cast hc
  have hl : 0 < Real.log (2 * c) := Real.log_pos (by linarith)
  have hLpos : 0 < L := by linarith
  have hb : Real.logb (2 * c) n = L / Real.log (2 * c) := by
    rw [Real.logb, hL]
  rw [hb] at hf
  have hden : 0 < (n : ℝ) * (L / Real.log (2 * c)) := by positivity
  have h1 : 4 * (c : ℝ) * size / (n * (L / Real.log (2 * c)))
      ≤ 4 * c * (n * L ^ (1 / 2 + ε / 2)) / (n * (L / Real.log (2 * c))) := by
    apply div_le_div_of_nonneg_right _ hden.le
    have : (0 : ℝ) ≤ 4 * c := by positivity
    exact mul_le_mul_of_nonneg_left hs this
  have h2 : 4 * (c : ℝ) * (n * L ^ (1 / 2 + ε / 2)) / (n * (L / Real.log (2 * c)))
      = (4 * c * Real.log (2 * c)) * L ^ (-1 / 2 + ε / 2) := by
    have e : L ^ (-1 / 2 + ε / 2) = L ^ (1 / 2 + ε / 2) / L := by
      rw [show (-1 / 2 + ε / 2 : ℝ) = (1 / 2 + ε / 2) - 1 by ring, Real.rpow_sub hLpos,
        Real.rpow_one]
    rw [e]
    field_simp
  have h3 : (4 * c * Real.log (2 * c)) * L ^ (-1 / 2 + ε / 2) ≤ L ^ (ε / 2) * L ^ (-1 / 2 + ε / 2) :=
    mul_le_mul_of_nonneg_right hK (Real.rpow_nonneg hLpos.le _)
  have h4 : L ^ (ε / 2) * L ^ (-1 / 2 + ε / 2) = L ^ (-1 / 2 + ε) := by
    rw [← Real.rpow_add hLpos]; ring_nf
  linarith

/-- Asymptotic arithmetic: size `n (log n)^{1/2+o(1)}` and the reduction bound give flow
`(log n)^{-1/2+o(1)}`. -/
lemma flow_arith (c : ℕ) (hc : 2 ≤ c) (size flow : ℕ → ℝ) (hsize : SizeBound size)
    (hred : ∀ n : ℕ, 2 ≤ n → flow n ≤ 4 * c * size n / (n * Real.logb (2 * c) n)) :
    FlowGapBound flow := by
  intro ε hε
  have hδ : 0 < ε / 2 := by linarith
  filter_upwards [hsize (ε / 2) hδ, eventually_log_rpow_ge (4 * c * Real.log (2 * c)) (ε / 2) hδ,
    eventually_ge_atTop 2, eventually_one_le_log] with n h1 h2 h3 h4
  exact flow_step c hc ε n h3 _ rfl h4 _ _ h1 h2 (hred n h3)

/-- Corollary 4: network coding gap `(log n)^{1/2-o(1)}` with maximum degree `O(1)`. -/
theorem cor4_network_gap (c : ℕ) (hc : 2 ≤ c) (F : NetFamily)
    (hsize : SizeBound F.size) (hred : CodingGapReduction c F) :
    (∀ n : ℕ, 2 ≤ n → F.maxDeg n ≤ c ∧ F.codingRate n = 1) ∧
    FlowGapBound F.flowRate ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
      0 < F.flowRate n → (Real.log n) ^ (1 / 2 - ε) ≤ F.codingRate n / F.flowRate n) := by
  refine ⟨fun n hn => ⟨(hred n hn).1, (hred n hn).2.1⟩,
    flow_arith c hc F.size F.flowRate hsize (fun n hn => (hred n hn).2.2), ?_⟩
  intro ε hε
  filter_upwards [flow_arith c hc F.size F.flowRate hsize (fun n hn => (hred n hn).2.2) ε hε,
    eventually_ge_atTop 2, eventually_one_le_log] with n h1 h2 h3 hpos
  have hL : 0 < Real.log n := by linarith
  rw [(hred n h2).2.1, le_div_iff₀ hpos]
  have : (Real.log n) ^ (1 / 2 - ε) * (Real.log n) ^ (-1 / 2 + ε) = 1 := by
    rw [← Real.rpow_add hL]; norm_num
  calc (Real.log n) ^ (1 / 2 - ε) * F.flowRate n
      ≤ (Real.log n) ^ (1 / 2 - ε) * (Real.log n) ^ (-1 / 2 + ε) :=
        mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hL.le _)
    _ = 1 := this

/-- An instance: size `n (log n)^{1/2}`, flow equal to the reduction bound. -/
noncomputable def instFam (c : ℕ) : NetFamily where
  maxDeg := fun _ => c
  codingRate := fun _ => 1
  flowRate := fun n => 4 * c * (n * (Real.log n) ^ (1 / 2 : ℝ)) / (n * Real.logb (2 * c) n)
  size := fun n => n * (Real.log n) ^ (1 / 2 : ℝ)

/-- A bad family: size `n^2`, flow rate `1`. -/
def badFam (c : ℕ) : NetFamily where
  maxDeg := fun _ => c
  codingRate := fun _ => 1
  flowRate := fun _ => 1
  size := fun n => (n : ℝ) ^ 2

lemma instFam_sizeBound (c : ℕ) : SizeBound (instFam c).size := by
  intro ε hε
  filter_upwards [eventually_one_le_log] with n h
  show (n : ℝ) * (Real.log n) ^ (1 / 2 : ℝ) ≤ n * (Real.log n) ^ (1 / 2 + ε)
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  apply mul_le_mul_of_nonneg_left _ hn
  exact Real.rpow_le_rpow_of_exponent_le h (by linarith)

lemma not_sizeBound_bad (c : ℕ) : ¬ SizeBound (badFam c).size := by
  intro h
  have := h (1 / 2) (by norm_num)
  have h2 := (this.and (eventually_log_rpow_ge 1 (1 / 4) (by norm_num))).and
    (eventually_ge_atTop 3)
  obtain ⟨n, ⟨h5, h6⟩, h7⟩ := h2.exists
  have hn : (3 : ℝ) ≤ n := by exact_mod_cast h7
  have hnpos : (0 : ℝ) < n := by linarith
  simp only [badFam] at h5
  -- n^2 ≤ n * (log n)^1 ; log n ≤ n
  have hlog : Real.log n ≤ n - 1 := Real.log_le_sub_one_of_pos hnpos
  have hL : 0 < Real.log n := Real.log_pos (by linarith)
  have : (Real.log n) ^ (1 / 2 + 1 / 2 : ℝ) = Real.log n := by
    rw [show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num, Real.rpow_one]
  rw [this] at h5
  nlinarith

/-- Non-vacuity: the hypotheses hold together on an instance, and the conclusion fails for a
family of too large circuits (which satisfies the reduction but not the size bound). -/
theorem cor4_content :
    (∀ c : ℕ, 2 ≤ c → SizeBound (instFam c).size ∧ CodingGapReduction c (instFam c)) ∧
    (∀ c : ℕ, 2 ≤ c → CodingGapReduction c (badFam c) ∧ ¬ FlowGapBound (badFam c).flowRate) := by
  refine ⟨fun c hc => ⟨instFam_sizeBound c, fun n hn => ⟨le_rfl, rfl, le_rfl⟩⟩,
    fun c hc => ⟨?_, ?_⟩⟩
  · intro n hn
    refine ⟨le_rfl, rfl, ?_⟩
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hc' : (2 : ℝ) ≤ c := by exact_mod_cast hc
    have hL : 0 < Real.log n := Real.log_pos (by linarith)
    have hb : 0 < Real.logb (2 * c) n :=
      Real.logb_pos (by linarith) (by linarith)
    show (1 : ℝ) ≤ 4 * c * (n : ℝ) ^ 2 / (n * Real.logb (2 * c) n)
    rw [le_div_iff₀ (by positivity)]
    have : Real.logb (2 * c) n ≤ n := by
      rw [Real.logb, div_le_iff₀ (Real.log_pos (by linarith))]
      have h1 : Real.log n ≤ n := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
      have h2 : (1 : ℝ) ≤ Real.log (2 * c) := by
        have := Real.add_one_le_exp 1
        rw [Real.le_log_iff_exp_le (by linarith)]
        have : Real.exp 1 ≤ 3 := (Real.exp_one_lt_d9).le.trans (by norm_num)
        linarith
      nlinarith
    nlinarith
  · intro h
    have := h (1 / 4) (by norm_num)
    have h2 := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 2
    obtain ⟨n, h5⟩ := (this.and h2).exists
    obtain ⟨h5, h6⟩ := h5
    have : (Real.log n) ^ (-1 / 2 + 1 / 4 : ℝ) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg (by simp at h6 ⊢; linarith) (by norm_num)
    simp only [badFam] at h5
    linarith

end ShorD

#print axioms ShorD.cor4_network_gap
#print axioms ShorD.cor4_content
