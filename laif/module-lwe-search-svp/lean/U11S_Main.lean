import MlweD
import U11P_Generic

/-!
# Gaussian sum in the hybrids of Lemma 8

For points of norm at least one, dyadic shells reduce the Gaussian sum to
a geometric series. The counting hypothesis concerns closed balls, including
the origin when it belongs to the set. For the integer lattice the Euclidean
ball lies in a product of integer intervals.

The estimate involves no primitive costs.
-/

open Real

noncomputable section

namespace U11S

variable {W : Type*}

/-- The closed ball of radius `t ≥ 1` contains at most `(2t + 1)^N` points of `Lam`. -/
def BallCount (N : ℕ) (Lam : Set W) (nrm : W → ℝ) : Prop :=
  ∀ t : ℝ, 1 ≤ t → ∃ B : Finset W,
    (∀ w, w ∈ B ↔ w ∈ Lam ∧ nrm w ≤ t) ∧ (B.card : ℝ) ≤ (2 * t + 1) ^ N

/-- The nonzero points of `Lam`. -/
abbrev Points [Zero W] (Lam : Set W) := {w : W // w ∈ Lam ∧ w ≠ 0}

/-- Gaussian weight on the nonzero points. -/
def weight [Zero W] (Lam : Set W) (nrm : W → ℝ) (a : ℝ) (w : Points Lam) : ℝ :=
  exp (-(π * a * nrm w.val ^ 2))

/-- Upper bound for the mass in the shell with radii `2^j` and `2^(j+1)`. -/
def shell (N : ℕ) (a : ℝ) (j : ℕ) : ℝ :=
  (5 * 2 ^ j : ℝ) ^ N * exp (-(π * a * 4 ^ j))

/-- The first shell has mass at most `ε exp(-2)`, with a further factor `2^(-j)`
in shell `j`. -/
theorem shell_decay (N : ℕ) {a ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : 2 * (N * log 5 + log (1 / ε) + 1) ≤ π * a) (j : ℕ) :
    shell N a j ≤ ε * exp (-2) / 2 ^ j := by
  rw [one_div, log_inv] at h
  have he := log_nonpos hε.le hε1
  have hn : 0 ≤ (N : ℝ) * log 5 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
  have h25 : (N : ℝ) * log 2 ≤ N * log 5 :=
    mul_le_mul_of_nonneg_left (log_le_log (by norm_num) (by norm_num)) (Nat.cast_nonneg _)
  have hbase : N * log 5 - log ε + 2 ≤ π * a := by linarith
  have hslope : N * log 2 + log 2 ≤ π * a := by
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hj : (1 : ℝ) + 3 * j ≤ 4 ^ j := by
    have hpow := one_add_mul_le_pow (show (-2 : ℝ) ≤ 3 by norm_num) j
    norm_num at hpow
    linarith
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
  have hgrowth : π * a * (1 + j) ≤ π * a * 4 ^ j :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hjlog := mul_le_mul_of_nonneg_left hslope hj0
  have hc : ((5 : ℝ) * 2 ^ j) ^ N = exp (N * (log 5 + j * log 2)) := by
    rw [← exp_log (by positivity : (0 : ℝ) < (5 * 2 ^ j) ^ N), log_pow,
      log_mul (by norm_num) (by positivity), log_pow]
  unfold shell
  rw [hc, ← exp_add, ← exp_log (by positivity : 0 < ε * exp (-2) / 2 ^ j),
    log_div (by positivity) (by positivity), log_mul hε.ne' (by positivity), log_exp, log_pow]
  exact exp_le_exp.mpr (by linarith only [hbase, hjlog, hgrowth])

/-- The majorant `ε / 2^(j+1)` sums to `ε`. -/
theorem shell_series (N : ℕ) {a ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : 2 * (N * log 5 + log (1 / ε) + 1) ≤ π * a) :
    Summable (shell N a) ∧ (∑' j, shell N a j) ≤ ε := by
  have hhalf : exp (-2) ≤ 1 / 2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp (2 : ℝ)])
  have hle : ∀ j : ℕ, shell N a j ≤ ε / 2 / 2 ^ j := by
    intro j
    refine (shell_decay N hε hε1 h j).trans (div_le_div_of_nonneg_right ?_ (by positivity))
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hhalf hε.le
  have hg := hasSum_geometric_two' ε
  have hs : Summable (shell N a) :=
    .of_nonneg_of_le (fun j => by unfold shell; positivity) hle hg.summable
  exact ⟨hs, (hs.tsum_le_tsum hle hg.summable).trans_eq hg.tsum_eq⟩

/-- The dyadic shell containing a radius at least one. -/
theorem dyadic_bounds (r : ℝ) (hr : 1 ≤ r) :
    (2 : ℝ) ^ Nat.log 2 ⌊r⌋₊ ≤ r ∧ r < 2 ^ (Nat.log 2 ⌊r⌋₊ + 1) := by
  have hr' := (Nat.one_le_floor_iff r).mpr hr
  constructor
  · have hlo := Nat.pow_log_le_self 2 (show ⌊r⌋₊ ≠ 0 by omega)
    exact le_trans (by exact_mod_cast hlo) (Nat.floor_le (by linarith : 0 ≤ r))
  · have hhi := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) ⌊r⌋₊
    have hu : (⌊r⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (Nat.log 2 ⌊r⌋₊ + 1) := by
      exact_mod_cast Nat.succ_le_of_lt hhi
    exact (Nat.lt_floor_add_one r).trans_le hu

section Estimate

variable [Zero W] {N : ℕ} {Lam : Set W} {nrm : W → ℝ} {a : ℝ}

/-- The mass of any finite subset of one dyadic shell is bounded by its
point count times the maximum Gaussian weight. -/
theorem shell_bound (ha : 0 < a) (hc : BallCount N Lam nrm)
    (j : ℕ) (F : Finset (Points Lam))
    (hF : ∀ w ∈ F, (2 : ℝ) ^ j ≤ nrm w.val ∧ nrm w.val < 2 ^ (j + 1)) :
    ∑ w ∈ F, weight Lam nrm a w ≤ shell N a j := by
  obtain ⟨B, hB, hcard⟩ := hc (2 ^ (j + 1)) (one_le_pow₀ (by norm_num))
  have hsize : F.card ≤ B.card := by
    apply Finset.card_le_card_of_injOn Subtype.val
    · intro w hw
      exact (hB w.val).mpr ⟨w.property.1, (hF w hw).2.le⟩
    · exact Subtype.val_injective.injOn
  have hcount : (F.card : ℝ) ≤ (5 * 2 ^ j : ℝ) ^ N := by
    have hsize' : (F.card : ℝ) ≤ B.card := by exact_mod_cast hsize
    refine hsize'.trans (hcard.trans ?_)
    apply pow_le_pow_left₀ (by positivity)
    exact_mod_cast MlweConstants.shell_count j
  have hterm : ∀ w ∈ F, weight Lam nrm a w ≤ exp (-(π * a * 4 ^ j)) := by
    intro w hw
    have hs : (4 : ℝ) ^ j ≤ nrm w.val ^ 2 := by
      have he : (4 : ℝ) ^ j = ((2 : ℝ) ^ j) ^ 2 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [he]
      exact pow_le_pow_left₀ (by positivity) (hF w hw).1 _
    exact exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hs (mul_pos pi_pos ha).le))
  calc
    _ ≤ ∑ _w ∈ F, exp (-(π * a * 4 ^ j)) := Finset.sum_le_sum hterm
    _ = (F.card : ℝ) * exp (-(π * a * 4 ^ j)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ shell N a j := mul_le_mul_of_nonneg_right hcount (exp_pos _).le

/-- The sum over all nonzero points is bounded by the sum of the shell estimates. -/
theorem sum_le_shells (ha : 0 < a)
    (hmin : ∀ w ∈ Lam, w ≠ 0 → 1 ≤ nrm w) (hc : BallCount N Lam nrm)
    (hs : Summable (shell N a)) :
    Summable (weight Lam nrm a) ∧ (∑' w, weight Lam nrm a w) ≤ ∑' j, shell N a j := by
  classical
  let idx : Points Lam → ℕ := fun w => Nat.log 2 ⌊nrm w.val⌋₊
  have hfin : ∀ F : Finset (Points Lam), ∑ w ∈ F, weight Lam nrm a w ≤ ∑' j, shell N a j := by
    intro F
    have hmem : ∀ w ∈ F, idx w ∈ F.image idx := fun w hw => Finset.mem_image_of_mem idx hw
    rw [← Finset.sum_fiberwise_of_maps_to hmem]
    refine le_trans (Finset.sum_le_sum fun j _ => ?_)
      (hs.sum_le_tsum (F.image idx) (fun j _ => by unfold shell; positivity))
    apply shell_bound ha hc
    intro w hw
    have hwj := (Finset.mem_filter.mp hw).2
    rw [← hwj]
    exact dyadic_bounds _ (hmin w.val w.property.1 w.property.2)
  have hn : 0 ≤ weight Lam nrm a := fun _ => (exp_pos _).le
  exact ⟨summable_of_sum_le hn hfin, Real.tsum_le_of_sum_le hn hfin⟩

/-- Every point has positive weight, so a summable Gaussian has a countable index set. -/
theorem points_countable (hs : Summable (weight Lam nrm a)) : Countable (Points Lam) := by
  apply Set.countable_univ_iff.mp
  apply hs.countable_support.mono
  intro w _
  change weight Lam nrm a w ≠ 0
  exact (exp_pos _).ne'

/-- Gaussian smoothing sum for a set with minimum nonzero norm one and
at most `(2t+1)^N` points in each closed ball about the origin of radius `t ≥ 1`. -/
theorem smoothing_sum (N : ℕ) (Lam : Set W) (nrm : W → ℝ) {a ε : ℝ}
    (hN : 1 ≤ N) (ha : 0 < a) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (h : 2 * (N * log 5 + log (1 / ε) + 1) ≤ π * a)
    (hmin : ∀ w ∈ Lam, w ≠ 0 → 1 ≤ nrm w) (hc : BallCount N Lam nrm) :
    Summable (weight Lam nrm a) ∧ Summable (shell N a) ∧
    (∑' w, weight Lam nrm a w) ≤ (∑' j, shell N a j) ∧ (∑' j, shell N a j) ≤ ε := by
  obtain ⟨hs, hb⟩ := shell_series N hε hε1 h
  obtain ⟨hw, hws⟩ := sum_le_shells ha hmin hc hs
  exact ⟨hw, hs, hws, hb⟩

/-- The Gaussian sum in Lemma 8 with `a = α² q²` and `ε = δ/(20m)`. -/
theorem smoothing_sum_lemma8 (N m : ℕ) (q α δ : ℝ) (Lam : Set W) (nrm : W → ℝ)
    (hN : 1 ≤ N) (hm : 1 ≤ m) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (h : MlweD.Lemma8Cond N m q α δ)
    (hmin : ∀ w ∈ Lam, w ≠ 0 → 1 ≤ nrm w) (hc : BallCount N Lam nrm) :
    Summable (weight Lam nrm (α ^ 2 * q ^ 2)) ∧ Summable (shell N (α ^ 2 * q ^ 2)) ∧
    (∑' w, weight Lam nrm (α ^ 2 * q ^ 2) w) ≤ (∑' j, shell N (α ^ 2 * q ^ 2) j) ∧
    (∑' j, shell N (α ^ 2 * q ^ 2) j) ≤ δ / (20 * m) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have h20 : 0 < 20 * (m : ℝ) := by linarith
  have he := div_pos hδ h20
  have he1 : δ / (20 * m) ≤ 1 := (div_le_one h20).mpr (by linarith)
  have hp := MlweD.smoothing_param_of_cond hm hδ h
  have ha : 0 < α ^ 2 * q ^ 2 := by
    have hlog := log_nonneg ((one_le_div he).mpr he1)
    have h5 : 0 ≤ (N : ℝ) * log 5 := mul_nonneg (Nat.cast_nonneg _) (log_nonneg (by norm_num))
    exact pos_of_mul_pos_right (show 0 < π * (α ^ 2 * q ^ 2) by linarith) pi_pos.le
  exact smoothing_sum N Lam nrm hN ha he he1 hp hmin hc

end Estimate

section IntegerLattice

/-- Euclidean norm of the coordinatewise real embedding of `ℤ^N`. -/
def integerNorm (N : ℕ) (x : Fin N → ℤ) : ℝ :=
  ‖(WithLp.toLp 2 (fun i => (x i : ℝ)) : EuclideanSpace ℝ (Fin N))‖

/-- Each coordinate is bounded in absolute value by the Euclidean norm. -/
theorem coordinate_le {N : ℕ} (x : Fin N → ℤ) (i : Fin N) :
    |(x i : ℝ)| ≤ integerNorm N x := by
  rw [← Real.norm_eq_abs]
  exact PiLp.norm_apply_le (WithLp.toLp 2 (fun k => (x k : ℝ)) : EuclideanSpace ℝ (Fin N)) i

/-- Nonzero integer vectors have Euclidean norm at least one. -/
theorem integer_min (N : ℕ) :
    ∀ x ∈ (Set.univ : Set (Fin N → ℤ)), x ≠ 0 → 1 ≤ integerNorm N x := by
  intro x _ hx
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  change x i ≠ 0 at hi
  exact le_trans (by exact_mod_cast Int.one_le_abs hi) (coordinate_le x i)

/-- The integer points in a closed Euclidean ball lie in the box
`[-⌊t⌋, ⌊t⌋]^N`, of cardinality `(2⌊t⌋+1)^N`. -/
theorem integer_count (N : ℕ) : BallCount N Set.univ (integerNorm N) := by
  classical
  intro t ht
  let I := Finset.Icc (-⌊t⌋) ⌊t⌋
  let B : Finset (Fin N → ℤ) := Fintype.piFinset fun _ : Fin N => I
  have hbox : ∀ x, integerNorm N x ≤ t → x ∈ B := by
    intro x hx
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi : |x i| ≤ ⌊t⌋ := by
      rw [Int.le_floor, Int.cast_abs]
      exact (coordinate_le x i).trans hx
    exact Finset.mem_Icc.mpr (abs_le.mp hi)
  have hI : (I.card : ℝ) ≤ 2 * t + 1 := by
    have ht0 : 0 ≤ ⌊t⌋ := Int.floor_nonneg.mpr (by linarith)
    have hcard : (I.card : ℤ) = ⌊t⌋ + 1 - (-⌊t⌋) :=
      Int.card_Icc_of_le _ _ (by omega)
    have hreal := congrArg (fun z : ℤ => (z : ℝ)) hcard
    push_cast at hreal
    linarith [Int.floor_le t]
  refine ⟨B.filter (fun x => integerNorm N x ≤ t), ?_, ?_⟩
  · intro x
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Set.mem_univ _, h.2⟩, fun h => ⟨hbox x h.2, h.2⟩⟩
  · have hsub := Finset.card_filter_le B (fun x => integerNorm N x ≤ t)
    have hsub' : ((B.filter (fun x => integerNorm N x ≤ t)).card : ℝ) ≤ B.card := by
      exact_mod_cast hsub
    refine hsub'.trans ?_
    unfold B
    rw [Fintype.card_piFinset_const, Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hI _

/-- In dimensions one and two, `m = δ = α = 1` and `q = 13` satisfy the
condition of Lemma 8 and give a Gaussian sum at most `1/20`. -/
theorem smoothing_sum_lemma8_nonvacuous (N : ℕ) (hN : N = 1 ∨ N = 2) :
    1 ≤ N ∧ MlweD.Lemma8Cond N 1 13 1 1 ∧
    (∀ x ∈ (Set.univ : Set (Fin N → ℤ)), x ≠ 0 → 1 ≤ integerNorm N x) ∧
    BallCount N Set.univ (integerNorm N) ∧
    Summable (weight Set.univ (integerNorm N) 169) ∧
    (∑' w, weight Set.univ (integerNorm N) 169 w) ≤ 1 / 20 := by
  have hpos : 1 ≤ N := by omega
  have hc : MlweD.Lemma8Cond N 1 13 1 1 := by
    unfold MlweD.Lemma8Cond
    rw [div_mul_eq_mul_div, div_le_iff₀ pi_pos]
    have h5 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5)
    have h20 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20)
    rcases hN with rfl | rfl <;> norm_num <;> linarith [pi_gt_three]
  obtain ⟨hs, _, hws, hb⟩ := smoothing_sum_lemma8 N 1 13 1 1 Set.univ (integerNorm N)
    hpos le_rfl one_pos le_rfl hc (integer_min N) (integer_count N)
  refine ⟨hpos, hc, integer_min N, integer_count N, ?_, ?_⟩
  · norm_num at hs
    exact hs
  · have h := hws.trans hb
    norm_num at h ⊢
    exact h

/-- The integer lattices in dimensions one and two satisfy both geometric
hypotheses and the full series comparison for `a = 169` and `ε = 1/20`. -/
theorem smoothing_sum_nonvacuous (N : ℕ) (hN : N = 1 ∨ N = 2) :
    1 ≤ N ∧ (0 : ℝ) < 169 ∧ (0 : ℝ) < 1 / 20 ∧ (1 : ℝ) / 20 ≤ 1 ∧
    2 * (N * log 5 + log (1 / (1 / 20)) + 1) ≤ π * 169 ∧
    (∀ x ∈ (Set.univ : Set (Fin N → ℤ)), x ≠ 0 → 1 ≤ integerNorm N x) ∧
    BallCount N Set.univ (integerNorm N) ∧
    Summable (weight Set.univ (integerNorm N) 169) ∧ Summable (shell N 169) ∧
    (∑' w, weight Set.univ (integerNorm N) 169 w) ≤ (∑' j, shell N 169 j) ∧
    (∑' j, shell N 169 j) ≤ 1 / 20 := by
  obtain ⟨hn, hc, hmin, hcount, _, _⟩ := smoothing_sum_lemma8_nonvacuous N hN
  have hp : 2 * (N * log 5 + log (1 / (1 / 20)) + 1) ≤ π * 169 := by
    have h := MlweD.smoothing_param_of_cond (by decide : 0 < 1) one_pos hc
    norm_num at h ⊢
    exact h
  refine ⟨hn, by norm_num, by norm_num, by norm_num, hp, hmin, hcount, ?_⟩
  exact smoothing_sum N Set.univ (integerNorm N) hn (by norm_num) (by norm_num)
    (by norm_num) hp hmin hcount

/-- In one dimension the squared Euclidean norm is the square of the coordinate. -/
theorem integerNorm_one_sq (x : Fin 1 → ℤ) : integerNorm 1 x ^ 2 = (x 0 : ℝ) ^ 2 := by
  unfold integerNorm
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_one] <;> rfl

/-- At `a = 1/16` the Gaussian series on the punctured integer line converges,
but the point `1` alone has weight greater than `1/20`. -/
theorem smoothing_sum_fails :
    (0 : ℝ) < 1 / 16 ∧ (0 : ℝ) < 1 / 20 ∧ (1 : ℝ) / 20 ≤ 1 ∧
    π * (1 / 16) < 2 * ((1 : ℝ) * log 5 + log (1 / (1 / 20)) + 1) ∧
    ¬ MlweD.Lemma8Cond 1 1 13 (1 / 52) 1 ∧
    (∀ x ∈ (Set.univ : Set (Fin 1 → ℤ)), x ≠ 0 → 1 ≤ integerNorm 1 x) ∧
    BallCount 1 Set.univ (integerNorm 1) ∧
    Summable (weight Set.univ (integerNorm 1) (1 / 16)) ∧
    1 / 20 < ∑' w, weight Set.univ (integerNorm 1) (1 / 16) w := by
  have hsmall : π * (1 / 16) < 2 * ((1 : ℝ) * log 5 + log (1 / (1 / 20)) + 1) := by
    linarith [pi_lt_four, log_nonneg (by norm_num : (1 : ℝ) ≤ 5),
      log_nonneg (by norm_num : (1 : ℝ) ≤ 1 / (1 / 20))]
  have hbad : ¬ MlweD.Lemma8Cond 1 1 13 (1 / 52) 1 := by
    intro hc
    have h := MlweD.smoothing_param_of_cond (by decide : 0 < 1) one_pos hc
    apply (not_le.mpr hsmall)
    norm_num at h ⊢
    exact h
  let L : Set (Fin 1 → ℤ) := Set.univ
  let coord : Points L → ℤ := fun w => w.val 0
  have hi : Function.Injective coord := by
    intro x y hxy
    apply Subtype.ext
    funext i
    rw [Subsingleton.elim i (0 : Fin 1)]
    exact hxy
  have hs : Summable (weight L (integerNorm 1) (1 / 16)) := by
    refine ((U11P.summable_gaussian_int 4 (by norm_num)).comp_injective hi).congr ?_
    intro w
    change exp (-π * ((w.val 0 : ℝ) / 4) ^ 2) = exp (-(π * (1 / 16) * integerNorm 1 w.val ^ 2))
    rw [integerNorm_one_sq]
    congr 1
    ring
  refine ⟨by norm_num, by norm_num, by norm_num, hsmall, hbad, integer_min 1, integer_count 1, hs, ?_⟩
  let u : Points L := ⟨fun _ => 1, Set.mem_univ _, by
    intro hu
    have hu0 := congrFun hu (0 : Fin 1)
    exact one_ne_zero (show (1 : ℤ) = 0 from hu0)⟩
  refine lt_of_lt_of_le ?_ (hs.le_tsum u (fun _ _ => (exp_pos _).le))
  unfold weight
  rw [integerNorm_one_sq]
  change 1 / 20 < exp (-(π * (1 / 16) * ((1 : ℤ) : ℝ) ^ 2))
  rw [Int.cast_one, one_pow, mul_one]
  linarith [pi_lt_four, add_one_le_exp (-(π * (1 / 16)))]

end IntegerLattice

end U11S
