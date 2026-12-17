import MultiFactorTheorem1
import U04T1_Params

/-!
The product has one leaf per selection bit. At height j each multiplication
has input width m 2^j. A single division follows the tree.
-/

namespace U04CM

noncomputable section

/-- Boolean multiplication on two x-bit inputs by Theorem 1.1 of
«Integer multiplication in time O(n log n)», in the form used in
[1, Lemma 4.1] and [3, Lemma 5.5]. -/
def MultiplicationCost (M : ℕ → ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∀ x : ℕ, 2 ≤ x → (M x : ℝ) ≤ a * x * Real.log x

/-- Division with remainder at width x by Newton iteration and fast
multiplication, as used in [3, Lemma 5.5 and Corollary 1.2] for reduction. -/
def DivisionCost (D : ℕ → ℕ) (b : ℝ) : Prop :=
  0 ≤ b ∧ ∀ x : ℕ, 2 ≤ x → (D x : ℝ) ≤ b * x * Real.log x

/-- Leaf selection followed by pairwise multiplications. -/
def tree (M : ℕ → ℕ) (w : ℕ) : ℕ → ℕ
  | 0 => w
  | l + 1 => 2 * tree M w l + M (w * 2 ^ l)

/-- Wires including the modulus, the division, the input bits and the output.
The dividend and modulus are zero extended to the common width x. -/
def wires (M D : ℕ → ℕ) (w l x : ℕ) : ℕ :=
  tree M w l + x + D x + 2 ^ l + x

theorem tree_eq_size (M : (x : ℕ) → U04T1.Circ (x + x) (x + x))
    (w : ℕ) (a : ℕ → ℕ) (l : ℕ) :
    ∀ off, tree (fun x => (M x).size) w l = (U04T1.prodTree M w a l off).size := by
  induction l with
  | zero => intro off; simp [tree, U04T1.prodTree_size]
  | succ l ih =>
    intro off
    rw [tree, U04T1.prodTree_size]
    simp only [Nat.succ_ne_zero, ite_false]
    rw [show l + 1 - 1 = l from rfl, ← ih off, ← ih (off + 2 ^ l), two_mul]

theorem wires_eq_size (M : (x : ℕ) → U04T1.Circ (x + x) (x + x))
    (D : (x : ℕ) → U04T1.Circ (x + x) x) (w l N : ℕ) (a : ℕ → ℕ) :
    wires (fun x => (M x).size) (fun x => (D x).size) w l (w * 2 ^ l) =
      (U04T1.prodMod M D w l N a).size + 2 ^ l + w * 2 ^ l := by
  rw [wires, U04T1.prodMod_size, tree_eq_size M w a l 0]

theorem tree_bound {M : ℕ → ℕ} {a : ℝ} (hM : MultiplicationCost M a)
    {w x : ℕ} (hw : 2 ≤ w) (l : ℕ) (hx : w * 2 ^ l ≤ x) :
    (tree M w l : ℝ) ≤ (w : ℝ) * 2 ^ l * (1 + a * l * Real.log x) := by
  induction l with
  | zero => simp [tree]
  | succ l ih =>
    have hy : 2 ≤ w * 2 ^ l := by
      have h := Nat.mul_le_mul_left w (show 1 ≤ 2 ^ l from Nat.one_le_two_pow)
      omega
    have hyx : w * 2 ^ l ≤ x := by rw [pow_succ, ← mul_assoc] at hx; omega
    have hlog := Real.log_le_log (by exact_mod_cast (by omega : 0 < w * 2 ^ l))
      (show ((w * 2 ^ l : ℕ) : ℝ) ≤ x by exact_mod_cast hyx)
    have ha := hM.1
    have hmul := (hM.2 _ hy).trans (mul_le_mul_of_nonneg_left hlog (by positivity))
    have ih' := ih hyx
    have hl := Real.log_nonneg (show (1 : ℝ) ≤ x by exact_mod_cast (by omega : 1 ≤ x))
    rw [tree]
    push_cast at hmul ⊢
    rw [pow_succ]
    linarith only [hmul, ih', show 0 ≤ a * w * (2 : ℝ) ^ l * Real.log x by positivity]

/-- At most twice as many leaves as factors. -/
theorem padding {d : ℕ} (hd : 1 ≤ d) :
    d ≤ 2 ^ Nat.clog 2 d ∧ 2 ^ Nat.clog 2 d < 2 * d := by
  refine ⟨Nat.le_pow_clog (by norm_num) d, ?_⟩
  by_cases h : 1 < d
  · have hp := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) h
    have hc := Nat.clog_pos (by norm_num : 1 < 2) h
    calc 2 ^ Nat.clog 2 d = 2 ^ (Nat.clog 2 d).pred * 2 := by
           rw [← pow_succ]
           exact congrArg (fun j : ℕ => (2 : ℕ) ^ j) (Nat.succ_pred_eq_of_pos hc).symm
      _ < 2 * d := by omega
  · have : d = 1 := by omega
    simp [this]

/-- Reduction width for every modulus up to and including 2^n. -/
def width (n d : ℕ) : ℕ := max (n + 1) (31 * d * 2 ^ Nat.clog 2 d)

def productWires (M D : ℕ → ℕ) (n d : ℕ) : ℕ :=
  wires M D (31 * d) (Nat.clog 2 d) (width n d)

/-- For the total dimension choice the tree already has room for the modulus. -/
theorem width_of_params {n k d r : ℕ} (hp : U04T1.Params n k d r (Nat.clog 2 d)) :
    width n d = 31 * d * 2 ^ Nat.clog 2 d := by
  have h : n < 31 * d * 2 ^ Nat.clog 2 d := by exact_mod_cast hp.x_bounds.1
  exact max_eq_right h

theorem width_bounds {n d r : ℕ} (hd : 1 ≤ d) (hdr : d ≤ r) (hr : r = ⌈Real.sqrt n⌉₊) :
    2 ^ Nat.clog 2 d ≤ width n d ∧ width n d ≤ 2 * (31 * r * r) := by
  have hn : n ≤ r ^ 2 := by
    have hs : Real.sqrt n ≤ r := by rw [hr]; exact Nat.le_ceil _
    have ht := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
    rw [Real.sq_sqrt (Nat.cast_nonneg n)] at ht
    exact_mod_cast ht
  have hl := (padding hd).2
  have h1 : 2 ^ Nat.clog 2 d ≤ 31 * d * 2 ^ Nat.clog 2 d := by
    simpa using Nat.mul_le_mul_right (2 ^ Nat.clog 2 d) (show 1 ≤ 31 * d by omega)
  refine ⟨h1.trans (le_max_right _ _), max_le ?_ ?_⟩
  · nlinarith [show 1 ≤ r by omega]
  · calc 31 * d * 2 ^ Nat.clog 2 d ≤ 31 * r * (2 * r) :=
           Nat.mul_le_mul (by omega) (by omega)
      _ = _ := by ring

set_option maxHeartbeats 800000 in
/-- Padded cost relative to the unpadded expression m r log r log(m r). -/
theorem wires_bound {M D : ℕ → ℕ} {a b : ℝ}
    (hM : MultiplicationCost M a) (hD : DivisionCost D b)
    {w l x r y : ℕ} (hw : 2 ≤ w) (ht : w * 2 ^ l ≤ x)
    (hi : 2 ^ l ≤ x) (hx : x ≤ 2 * y) (hy : 2 ≤ y)
    (hr : 2 ≤ r) (hl : 2 ^ l ≤ 2 * r) :
    (wires M D w l x : ℝ) ≤
      (32 + 16 * a + 8 * b) * (y * Real.log r * Real.log y) := by
  have h2 : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : (2 : ℝ) ≤ y := by exact_mod_cast hy
  have hx2 : 2 ≤ x := by
    have h := Nat.mul_le_mul_left w (show 1 ≤ 2 ^ l from Nat.one_le_two_pow)
    omega
  have h4 : (2 : ℝ) ≤ x := by exact_mod_cast hx2
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrL := Real.log_le_log (by norm_num) h2
  have hyL := Real.log_le_log (by norm_num) h3
  have hrr : 1 / 2 ≤ Real.log r := hlog2.trans hrL
  have hyy : 1 / 2 ≤ Real.log y := hlog2.trans hyL
  have hxl : Real.log x ≤ 2 * Real.log y := by
    have hxy : (x : ℝ) ≤ (2 : ℝ) * y := by exact_mod_cast hx
    have h := Real.log_le_log (by linarith) hxy
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (ne_of_gt (by linarith : (0 : ℝ) < y))] at h
    linarith
  have hll : (l : ℝ) ≤ 4 * Real.log r := by
    have hle : (2 : ℝ) ^ l ≤ (2 : ℝ) * r := by exact_mod_cast hl
    have h := Real.log_le_log (by positivity) hle
    rw [Real.log_pow, Real.log_mul (by norm_num : (2 : ℝ) ≠ 0)
      (ne_of_gt (by linarith : (0 : ℝ) < r))] at h
    linarith [mul_le_mul_of_nonneg_left hlog2 (show (0 : ℝ) ≤ l by positivity)]
  have ha := hM.1
  have hb := hD.1
  have hxL := Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)
  have hrl : 0 ≤ Real.log r := by linarith
  have hyl : 0 ≤ Real.log y := by linarith
  have hxy : (x : ℝ) ≤ (2 : ℝ) * y := by exact_mod_cast hx
  have htx : (w : ℝ) * 2 ^ l ≤ x := by exact_mod_cast ht
  have hix : (2 : ℝ) ^ l ≤ x := by exact_mod_cast hi
  have htree : (tree M w l : ℝ) ≤ (2 : ℝ) * y * (1 + a * (4 * Real.log r) * (2 * Real.log y)) := by
    refine (tree_bound hM hw l ht).trans ?_
    refine mul_le_mul (htx.trans hxy) ?_ (by positivity) (by positivity)
    exact add_le_add le_rfl (mul_le_mul (mul_le_mul_of_nonneg_left hll ha)
      hxl hxL (by positivity))
  have hdiv : (D x : ℝ) ≤ b * ((2 : ℝ) * y) * (2 * Real.log y) := by
    refine (hD.2 x hx2).trans ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left hxy hb) hxl hxL (by positivity)
  have hsmall := mul_le_mul hrr hyy (by norm_num) hrl
  have hbase := mul_le_mul_of_nonneg_left hsmall (show (0 : ℝ) ≤ y by positivity)
  have hbd := mul_le_mul_of_nonneg_right hrr (show 0 ≤ b * y * Real.log y by positivity)
  unfold wires
  push_cast
  linarith only [htree, hdiv, hbase, hbd, hix, hxy]

def wireFactor (a b : ℝ) : ℝ := (32 + 16 * a + 8 * b) * 2000

theorem product_bound {M D : ℕ → ℕ} {a b : ℝ}
    (hM : MultiplicationCost M a) (hD : DivisionCost D b)
    {n d : ℕ} (hn : 4 ≤ n) (hd : 1 ≤ d) (hdr : d ≤ ⌈Real.sqrt n⌉₊) :
    (productWires M D n d : ℝ) ≤ wireFactor a b * (n * Real.log n ^ 2) := by
  let r := ⌈Real.sqrt n⌉₊
  have hr : 2 ≤ r := by
    have hs : (2 : ℝ) ≤ Real.sqrt n := by
      have hs := Real.sq_sqrt (Nat.cast_nonneg n)
      have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
      nlinarith [Real.sqrt_nonneg n]
    exact_mod_cast (hs.trans (Nat.le_ceil (Real.sqrt n)))
  obtain ⟨hi, hx⟩ := width_bounds hd hdr rfl
  have ht : 31 * d * 2 ^ Nat.clog 2 d ≤ width n d := le_max_right _ _
  have hy : 2 ≤ 31 * r * r := by nlinarith
  have hl : 2 ^ Nat.clog 2 d ≤ 2 * r :=
    (padding hd).2.le.trans (Nat.mul_le_mul_left 2 hdr)
  have h := wires_bound hM hD (by omega : 2 ≤ 31 * d) ht hi hx hy hr hl
  have hc := MultiFactor.cost_arithmetic n hn r rfl (31 * r) le_rfl
  have ha := hM.1
  have hb := hD.1
  refine h.trans ?_
  have h' := mul_le_mul_of_nonneg_left hc (show 0 ≤ 32 + 16 * a + 8 * b by positivity)
  unfold wireFactor
  push_cast at h' ⊢
  linarith only [h']

end
end U04CM
