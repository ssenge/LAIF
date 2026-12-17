import U04CM_Sampler
import MultiFactorFix2

/-!
Lean: cost model with named primitive costs.

* Multiplication and division with remainder, [1, Lemma 4.1] and [3, Lemma 5.5].
* Reversible conversion, [1, Lemma 4.2] and [3, Lemma A.1].
* Modular multiplication, [3, Corollary 1.2].
* Oracle initialization and loop operations, [3, Lemmas 4.1, 5.1, 5.2, 5.4].
* Sampling precision, state preparation and Fourier transforms, [4, Lemma 3].
-/

namespace U04CM

noncomputable section

/-- Uniform product estimate for any smaller number of factors. -/
theorem product_arithmetic {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d)
    (hdr : d ≤ ⌈Real.sqrt n⌉₊) (m : ℕ) (hm : m ≤ 31 * d) :
    ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d) ≤
      2000 * n * (Real.log n) ^ 2 := by
  let r := ⌈Real.sqrt n⌉₊
  have hmr := hm.trans (Nat.mul_le_mul_left 31 hdr)
  have hc := MultiFactor.cost_arithmetic n hn r rfl m hmr
  rcases Nat.eq_zero_or_pos m with rfl | hm0
  · simp <;> positivity
  have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h2 : (d : ℝ) ≤ r := by exact_mod_cast hdr
  have h3 : (1 : ℝ) ≤ m * (d : ℝ) := by
    exact_mod_cast (show 1 ≤ m * d from Nat.mul_pos hm0 hd)
  have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ m by positivity)
  have h5 := Real.log_le_log (by linarith) h2
  have h6 := Real.log_le_log (by linarith) h4
  have h7 := Real.log_nonneg (h1.trans h2)
  push_cast at hc ⊢
  exact le_trans (mul_le_mul (mul_le_mul h4 h5 (Real.log_nonneg h1) (by positivity))
    h6 (Real.log_nonneg h3) (by positivity)) hc

/-- The logarithmic dimension for a positive modulus greater than one. -/
theorem dimension {n N : ℕ} (hN : 2 ≤ N) (hNn : N ≤ 2 ^ n) :
    1 ≤ ⌈Real.sqrt (Real.log N)⌉₊ ∧
    ⌈Real.sqrt (Real.log N)⌉₊ ≤ ⌈Real.sqrt n⌉₊ ∧
    (100 ≤ n → (⌈Real.sqrt (Real.log N)⌉₊ : ℝ) ≤ Real.sqrt n) := by
  have h2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hpow : (N : ℝ) ≤ 2 ^ n := by exact_mod_cast hNn
  have hlog := Real.log_le_log (by linarith) hpow
  rw [Real.log_pow] at hlog
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have h := mul_le_mul_of_nonneg_left
    (show Real.log 2 ≤ 0.81 by linarith [Real.log_two_lt_d9]) hn0
  have hle : Real.log N ≤ n := by linarith
  have hpos : 0 < Real.log N := Real.log_pos (by linarith)
  refine ⟨Nat.ceil_pos.mpr (Real.sqrt_pos.2 hpos), Nat.ceil_mono (Real.sqrt_le_sqrt hle), ?_⟩
  intro hn
  have hn' : (100 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 10 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith only [hn'])
  have hs' : Real.sqrt (Real.log N) ≤ 0.9 * Real.sqrt n := by
    apply (Real.sqrt_le_left (mul_nonneg (by norm_num : (0 : ℝ) ≤ 0.9)
      (Real.sqrt_nonneg (n : ℝ)))).mpr
    rw [mul_pow, Real.sq_sqrt hn0]
    linarith only [hlog, h]
  linarith only [hs, hs', Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log N))]

/-- The binary encoding of every eligible prime and of the modulus fits.
The last two inequalities count gates and qubits of one sample. -/
def PerCall (p : Costs) (a b c : ℝ) (n N k d : ℕ) : Prop :=
  Nat.size ⌊Real.exp (21 * (d : ℝ))⌋₊ ≤ 31 * d ∧
  N < 2 ^ width n d ∧
  (∀ m : ℕ, m ≤ 31 * d → ((m * d : ℕ) : ℝ) * Real.log d * Real.log (m * d) ≤
    2000 * n * (Real.log n) ^ 2) ∧
  (gates p n k d : ℝ) ≤ gateFactor a b c * (Real.sqrt n * n) * (Real.log n) ^ 2 ∧
  (qubits p n k d : ℝ) ≤ qubitFactor a b c * n * (Real.log n) ^ 2

/-- Theorem 1 for factoring (k = 1) and discrete logarithms (k = 2).
The prime dimension is ⌈√(log N)⌉. For total dimension ⌈√n⌉ the
number of primes is ⌈√n⌉ minus k and the sample count is ⌈√n⌉ + 4. -/
theorem theorem1 (p : Costs) (a b c : ℝ)
    (hM : MultiplicationCost p.mul a) (hD : DivisionCost p.div b)
    (hR : ConversionCost p c) (hG : ModularCost p c) (hI : SetupCost p c)
    (hS : RegevStepCost p c) (hF : SamplingCost p c) :
    ∀ n N k : ℕ, 4 ≤ n → 2 ≤ N → N ≤ 2 ^ n → 1 ≤ k → k ≤ 2 →
      (let d := ⌈Real.sqrt (Real.log N)⌉₊
       (calls d k : ℝ) ≤ Real.sqrt n + 7 ∧
       (100 ≤ n → (calls d k : ℝ) ≤ Real.sqrt n + 6) ∧
       PerCall p a b c n N k d) ∧
      (115600 ≤ n →
       let r := ⌈Real.sqrt n⌉₊
       let d := r - k
       U04T1.Params n k d r (Nat.clog 2 d) ∧
       calls d k = r + 4 ∧ (calls d k : ℝ) ≤ Real.sqrt n + 6 ∧
       PerCall p a b c n N k d) := by
  intro n N k hn hN hNn hk1 hk2
  let r := ⌈Real.sqrt n⌉₊
  have hceil : (r : ℝ) < Real.sqrt n + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  have allD : ∀ d : ℕ, 1 ≤ d → d ≤ r → PerCall p a b c n N k d := by
    intro d hd hdr
    have hw : n < width n d := le_max_left (n + 1) _
    exact ⟨MultiFactor.bits_le d hd,
      hNn.trans_lt (Nat.pow_lt_pow_right (by norm_num) hw),
      product_arithmetic hn hd hdr, sampler_bound hM hD hR hG hI hS hF hn hk2 hd hdr⟩
  constructor
  · obtain ⟨hd, hdr, hlarge⟩ := dimension hN hNn
    have hd' : (⌈Real.sqrt (Real.log N)⌉₊ : ℝ) ≤ r := by exact_mod_cast hdr
    have hk' : (k : ℝ) ≤ 2 := by exact_mod_cast hk2
    refine ⟨?_, ?_, allD _ hd hdr⟩
    · dsimp [calls]
      push_cast
      linarith
    · intro h100
      dsimp [calls]
      push_cast
      linarith [hlarge h100]
  · intro hn0
    have hr : 340 ≤ r := by
      have hn' : (115600 : ℝ) ≤ n := by exact_mod_cast hn0
      have hs : 340 ≤ Real.sqrt n := Real.le_sqrt_of_sq_le (by linarith only [hn'])
      exact_mod_cast hs.trans (Nat.le_ceil (Real.sqrt n))
    have hd : 1 ≤ r - k := by omega
    have hcall : calls (r - k) k = r + 4 := by unfold calls; omega
    refine ⟨⟨hn0, ⟨hk1, hk2⟩, rfl, rfl, padding hd⟩, hcall, ?_,
      allD _ hd (Nat.sub_le _ _)⟩
    change (calls (r - k) k : ℝ) ≤ _
    rw [hcall]
    push_cast
    linarith

/-- A numerical model with linear arithmetic, two gates and two qubits per
wire, and two loop iterations per precision bit. -/
def exampleCosts : Costs where
  mul := id
  div := id
  revG := fun w => 2 * w
  revQ := fun w => 2 * w
  modG := id
  modQ := id
  setup := id
  rounds := fun t => 2 * t
  op51 := id
  op52 := id
  swap := id
  registers := fun n => 100 * n
  precision := fun n => 50 * ⌈Real.sqrt n⌉₊
  transforms := id

/-- Simultaneous primitive costs, with modulus 15 and both possible
numbers of extra elements at input size 340². -/
theorem theorem1_nonvacuous :
    MultiplicationCost exampleCosts.mul 2 ∧ DivisionCost exampleCosts.div 2 ∧
    ConversionCost exampleCosts 100 ∧ ModularCost exampleCosts 100 ∧
    SetupCost exampleCosts 100 ∧ RegevStepCost exampleCosts 100 ∧
    SamplingCost exampleCosts 100 ∧
    (∀ k : ℕ, 1 ≤ k → k ≤ 2 → ∃ n N : ℕ, n = 115600 ∧ N = 15 ∧
      4 ≤ n ∧ 2 ≤ N ∧ N ≤ 2 ^ n ∧ 1 ≤ k ∧ k ≤ 2) := by
  have hlin : ∀ x : ℕ, 2 ≤ x → (x : ℝ) ≤ (2 : ℝ) * x * Real.log x := by
    intro x h
    have hx : (2 : ℝ) ≤ x := by exact_mod_cast h
    have hl := Real.log_le_log (by norm_num) hx
    have hhalf : (1 / 2 : ℝ) ≤ Real.log x := by linarith [Real.log_two_gt_d9]
    linarith [mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ x by positivity)]
  have hlog : ∀ n : ℕ, 4 ≤ n → (n : ℝ) ≤ 100 * (n * Real.log n) := by
    intro n hn
    linarith [hlin n (by omega), show (0 : ℝ) ≤ n by positivity]
  refine ⟨⟨by norm_num, hlin⟩, ⟨by norm_num, hlin⟩, ⟨by norm_num, ?_⟩,
    fun n hn => ⟨hlog n hn, hlog n hn⟩, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro w
    change ((2 * w : ℕ) : ℝ) ≤ 100 * w ∧ 2 * w ≤ 2 * w
    push_cast
    constructor
    · linarith [show (0 : ℝ) ≤ w by positivity]
    · exact le_rfl
  · intro n hn
    change (n : ℝ) ≤ 100 * (Real.sqrt n * n)
    nlinarith [(scales hn).1, show (0 : ℝ) ≤ n by positivity]
  · intro t
    change ((2 * t : ℕ) : ℝ) ≤ 100 * t
    push_cast
    linarith [show (0 : ℝ) ≤ t by positivity]
  · intro n _
    simp only [exampleCosts, id_eq, Nat.cast_mul, Nat.cast_ofNat]
    have hn0 : (0 : ℝ) ≤ n := by positivity
    constructor
    · linarith
    constructor
    · linarith
    constructor <;> linarith
  · intro n hn
    refine ⟨?_, hlog n hn⟩
    change ((50 * ⌈Real.sqrt n⌉₊ : ℕ) : ℝ) ≤ 100 * Real.sqrt n
    push_cast
    linarith [(scales hn).1, Nat.ceil_lt_add_one (Real.sqrt_nonneg (n : ℝ))]
  · intro k hk hk'
    refine ⟨115600, 15, rfl, rfl, by norm_num, by norm_num, ?_, hk, hk'⟩
    exact le_trans (by norm_num : 15 ≤ 2 ^ 4)
      (Nat.pow_le_pow_right (by norm_num) (by norm_num))

/-- Changing only the initialization to n⁵ gates. -/
def inflated : Costs := { exampleCosts with setup := fun n => n ^ 5 }

/-- Without the initialization bound every proposed gate constant fails,
uniformly in the prime count and the number of extra elements. -/
theorem theorem1_needs_setup :
    MultiplicationCost inflated.mul 2 ∧ DivisionCost inflated.div 2 ∧
    ConversionCost inflated 100 ∧ ModularCost inflated 100 ∧
    RegevStepCost inflated 100 ∧ SamplingCost inflated 100 ∧
    (∀ C : ℝ, ∃ n : ℕ, 4 ≤ n ∧ ∀ d k : ℕ,
      ¬ (gates inflated n k d : ℝ) ≤ C * (Real.sqrt n * n) * (Real.log n) ^ 2) := by
  obtain ⟨hm, hd, hr, hg, _, hs, hf, _⟩ := theorem1_nonvacuous
  refine ⟨hm, hd, hr, hg, hs, hf, ?_⟩
  intro C
  obtain ⟨n, _, _, hn, _, _, hbad⟩ := MultiFactor.cost_needs_hypothesis C
  refine ⟨n, hn, ?_⟩
  intro d k h
  have hsetup : inflated.setup n ≤ gates inflated n k d := by
    unfold gates
    exact le_trans (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)) (Nat.le_add_right _ _)
  change n ^ 5 ≤ gates inflated n k d at hsetup
  have hle : (n : ℝ) ^ 5 ≤ gates inflated n k d := by exact_mod_cast hsetup
  exact hbad (hle.trans h)

end
end U04CM
