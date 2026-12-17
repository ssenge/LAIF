import U10CM_Templates

/-! Reversible arithmetic, controlled products and Fourier transform counts. -/

namespace U10CM
open Filter ShorC Finset
noncomputable section

abbrev Cost := ℝ → ℝ

/-- Padding a product tree or a decoder to a power of two at most doubles its width. -/
lemma padded_le {d : ℕ} (hd : 1 < d) : 2 ^ Nat.clog 2 d ≤ 2 * d := by
  have hp := Nat.clog_pos (by decide : 1 < 2) hd
  have h := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) hd
  have he : (Nat.clog 2 d).pred + 1 = Nat.clog 2 d := Nat.succ_pred_eq_of_pos hp
  calc
    _ = 2 ^ ((Nat.clog 2 d).pred + 1) := by rw [he]
    _ = 2 * 2 ^ (Nat.clog 2 d).pred := pow_succ' _ _
    _ ≤ _ := Nat.mul_le_mul_left 2 h.le

/-- The two widths used in reciprocal reduction, padded to a common gate budget. -/
def block (M : Cost) (x : ℝ) : ℝ := max x (max (M x) (M (2 * x)))

lemma block_ge (M : Cost) (x : ℝ) : x ≤ block M x := le_max_left _ _

lemma double_cost {M : Cost} (h : Thm1Cost (1 / 2) M) :
    Bnd 1 (1 / 2) (fun x => M (2 * x)) := by
  intro ε he
  obtain ⟨C, N, hc, hC⟩ := Bnd.exists_nonneg h ε he
  refine ⟨2 * C * 2 ^ (1 / 2 + ε), max N 3, fun x hx => ?_⟩
  have hx3 : 3 ≤ x := (le_max_right _ _).trans hx
  have hx0 : 0 < x := by linarith
  have hl := one_le_log_of_three hx3
  have hl' : 0 ≤ Real.log (2 * x) := Real.log_nonneg (by linarith)
  have he' : Real.log (2 * x) ≤ 2 * Real.log x := by
    rw [Real.log_mul (by norm_num) hx0.ne']
    linarith [Real.log_two_lt_d9]
  have hp : Real.log (2 * x) ^ (1 / 2 + ε) ≤ 2 ^ (1 / 2 + ε) * Real.log x ^ (1 / 2 + ε) := by
    rw [← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hl' he' (by linarith)
  have hb := hC (2 * x) (by linarith [le_max_left N (3 : ℝ)])
  rw [Real.rpow_one] at hb ⊢
  exact hb.trans ((mul_le_mul_of_nonneg_left hp (show 0 ≤ C * (2 * x) by positivity)).trans
    (le_of_eq (by ring)))

lemma max_cost {f g : Cost} (hf : Bnd 1 (1 / 2) f) (hg : Bnd 1 (1 / 2) g) :
    Bnd 1 (1 / 2) (fun x => max (f x) (g x)) := by
  intro ε he
  obtain ⟨C, N, hc, hC⟩ := hf.exists_nonneg ε he
  obtain ⟨D, K, hd, hD⟩ := hg.exists_nonneg ε he
  refine ⟨C + D, max (max N K) 3, fun x hx => ?_⟩
  obtain ⟨hnk, hx3⟩ := max_le_iff.mp hx
  obtain ⟨hn, hk⟩ := max_le_iff.mp hnk
  have hx0 : 0 < x := by linarith
  have hl : 0 < Real.log x := Real.log_pos (by linarith)
  rw [add_mul, add_mul]
  exact max_le ((hC x hn).trans (le_add_of_nonneg_right (by positivity)))
    ((hD x hk).trans (le_add_of_nonneg_left (by positivity)))

lemma block_cost {M : Cost} (h : Thm1Cost (1 / 2) M) :
    Thm1Cost (1 / 2) (block M) :=
  max_cost (bnd_id (by norm_num)) (max_cost h (double_cost h))

/-- Four gates per Boolean gate in each direction and one per output. -/
def clean (s o : ℝ) : ℝ := 4 * s + o + 4 * s

def revGates (M : Cost) (x : ℝ) := clean (block M x) (2 * x)
def revAncillas (M : Cost) (x : ℝ) := block M x

/-- With reciprocal scale W above the product p, one conditional subtraction
suffices for every positive modulus. -/
lemma one_correction {p W N : ℕ} (hp : p < W) (hn : 0 < N) :
    let q := p * (W / N) / W
    let r := p - q * N
    q * N ≤ p ∧ r < 2 * N ∧ (if r < N then r else r - N) = p % N := by
  intro q r
  have hw : 0 < W := by omega
  have hq : q * W ≤ p * (W / N) := Nat.div_mul_le_self _ _
  have hq' : p * (W / N) < (q + 1) * W :=
    (Nat.div_lt_iff_lt_mul hw).mp (Nat.lt_succ_self _)
  have hw' : W < (W / N + 1) * N :=
    (Nat.div_lt_iff_lt_mul hn).mp (Nat.lt_succ_self _)
  have hlo : q * N ≤ p := by
    apply (Nat.mul_le_mul_right_iff hw).mp
    linarith only [Nat.mul_le_mul_right N hq, Nat.mul_le_mul_left p (Nat.div_mul_le_self W N)]
  have hhi : p < (q * N + 2 * N) := by
    apply (Nat.mul_lt_mul_right hw).mp
    linarith only [Nat.mul_le_mul_left p hw'.le, Nat.mul_le_mul_right N hq'.le,
      (Nat.mul_lt_mul_right hn).mpr hp]
  have hr : r + q * N = p := Nat.sub_add_cancel hlo
  have hr' : r % N = p % N := (Nat.add_mul_mod_self_right r q N).symm.trans
    (congrArg (fun z => z % N) hr)
  refine ⟨hlo, by omega, ?_⟩
  rw [← hr']
  split
  · exact (Nat.mod_eq_of_lt (by omega)).symm
  · have e : r - N + N = r := by omega
    have h : (r - N + N) % N = r - N := by
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [e] at h
    exact h.symm

/-- Three products, constants, two subtractions and selection of the corrected residue. -/
def reduction (M : Cost) (x : ℝ) :=
  3 * block M x + (4 * x + 1) + 2 * (5 * (x + 1)) + 3 * x

/-- Forward computation, controlled swap, negative control and inverse product. -/
def controlGates (M : Cost) (x : ℝ) :=
  let g := clean (reduction M x) x
  g + 3 * x + (g + 2) + g

def controlAncillas (M : Cost) (x : ℝ) := x + reduction M x

lemma simulation_cost (M : Cost) : BennettRev (block M) (revGates M) (revAncillas M) := by
  refine ⟨10, by norm_num, fun x hx => ?_⟩
  unfold revGates revAncillas clean
  constructor <;> linarith [block_ge M x]

lemma modular_cost (M : Cost) :
    ModMulStep (revGates M) (revAncillas M) (controlGates M) (controlAncillas M) := by
  refine ⟨256, by norm_num, fun x hx => ?_⟩
  dsimp only [revGates, revAncillas, controlGates, controlAncillas, reduction, clean]
  constructor <;> linarith [block_ge M x]

/-- Corollary 2. Both counters are uniform in the hardwired modulus and unit. -/
theorem corollary2 {M : Cost} (h : Thm1Cost (1 / 2) M) :
    Bnd 1 (1 / 2) (revGates M) ∧ Bnd 1 (1 / 2) (revAncillas M) ∧
    Bnd 1 (1 / 2) (controlGates M) ∧ Bnd 1 (1 / 2) (controlAncillas M) :=
  cor2_arith (by norm_num) (block_cost h) (simulation_cost M) (modular_cost M)

/-- The parameter range of the exact transform in [5, Sections 3 and 5]. -/
lemma exponent_width {N n m : ℕ} (hN : N < 2 ^ n) (hm : 2 ^ m < 2 * N ^ 2) :
    m ≤ 2 * n := by
  have h : (2 : ℕ) ^ m < 2 ^ (2 * n + 1) := by
    rw [pow_succ, mul_comm 2 n, pow_mul]
    nlinarith [Nat.pow_lt_pow_left hN (by decide : (2 : ℕ) ≠ 0)]
  have := (pow_lt_pow_iff_right₀ (by decide : (1 : ℕ) < 2)).mp h
  omega

def fourier (m : ℕ) : ℕ := m + (∑ i ∈ range m, i) + 3 * (m / 2)

lemma fourier_le (m : ℕ) : fourier m ≤ m + m * m + 3 * m := by
  have h : (∑ i ∈ range m, i) ≤ m * m := by
    calc
      _ ≤ ∑ _i ∈ range m, m := sum_le_sum fun i hi => (mem_range.mp hi).le
      _ = _ := by simp
  unfold fourier
  omega

def orderGates (M : Cost) (n m : ℕ) : ℝ :=
  1 + (m : ℝ) + (∑ _i ∈ range m, controlGates M n) + (fourier m : ℝ)

def orderBudget (M : Cost) (x : ℝ) := 2 * x * controlGates M x + 15 * x ^ 2

lemma order_bound (M : Cost) {n m : ℕ} (hn : 1 ≤ n) (hm : m ≤ 2 * n) :
    orderGates M n m ≤ orderBudget M n := by
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (m : ℝ) ≤ 2 * n := by exact_mod_cast hm
  have h3 : (fourier m : ℝ) ≤ (m : ℝ) + m * (m : ℝ) + 3 * m := by
    exact_mod_cast fourier_le m
  have hc : 0 ≤ controlGates M n := by
    dsimp only [controlGates, clean, reduction]
    linarith [block_ge M n]
  unfold orderGates orderBudget
  rw [sum_const, card_range, nsmul_eq_mul]
  nlinarith [mul_le_mul_of_nonneg_right h2 hc, pow_le_pow_left₀ (Nat.cast_nonneg m) h2 2]

lemma order_cost (M : Cost) : ShorCircuitCost (controlGates M) (orderBudget M) := by
  refine ⟨3, by norm_num, fun x hx => ?_⟩
  have hc : 15 * x ≤ controlGates M x := by
    dsimp only [controlGates, clean, reduction]
    linarith [block_ge M x]
  have hx0 : 0 ≤ x := by linarith
  unfold orderBudget
  nlinarith [mul_le_mul_of_nonneg_left hc hx0, mul_nonneg hx0 (Real.log_nonneg hx)]

/-- Corollary 3(a). The exponent register controls m products with one shared work register. -/
theorem corollary3a {M : Cost} (h : Thm1Cost (1 / 2) M) :
    Bnd 2 (1 / 2) (orderBudget M) ∧
    ∀ n N a m : ℕ, 1 ≤ n → 2 ^ (n - 1) ≤ N → N < 2 ^ n → Nat.Coprime a N →
      N ^ 2 ≤ 2 ^ m → 2 ^ m < 2 * N ^ 2 → orderGates M n m ≤ orderBudget M n :=
  ⟨cor3_arith_shor (by norm_num) (corollary2 h).2.2.1 (order_cost M),
   fun _ _ _ _ hn _ hN _ _ hm => order_bound M hn (exponent_width hN hm)⟩

end
end U10CM
