import U02C3_Iface

/-!
Consistent `U02CM.Path` traces for functions with collisions, a positive-mass
fault measure satisfying the tail hypothesis `U02CM.Chernoff`, and failing
cases showing necessity of the `History` and `Promised` conditions.

The traces are consistent for functions with collisions; no claim is made
about the run of an algorithm.
-/

noncomputable section
namespace U02C3

open Finset Real MeasureTheory U02CM U02T1

/-! ### Radius and floor helpers -/

theorem cls_sdiff {α β : Type} [DecidableEq α] [DecidableEq β]
    (D A : Finset α) (f : α → β) (u : β) :
    CollList.cls (D \ A) f u = CollList.cls D f u \ A := by
  ext x
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_sdiff]
  tauto

theorem radius_bounds {N i : ℕ} {b : Bool} (hN : 512 ≤ N)
    (hlive : (2 : ℝ) ^ i < U02CM.cutoff N b) :
    2 ≤ U02CM.radius N b ((2 : ℝ) ^ i) ∧ U02CM.radius N b ((2 : ℝ) ^ i) ≤ (N : ℝ) / 4 := by
  have hn : (12 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 12 ≤ N)
  have hg : (1 : ℝ) ≤ (2 : ℝ) ^ i := one_le_pow₀ (by norm_num)
  cases b with
  | false =>
    simp only [U02CM.radius, Bool.false_eq_true, ite_false]
    have h := CollListMain.rg_bounds hn hg hlive
    exact ⟨h.1, h.2.1⟩
  | true =>
    simp only [U02CM.radius, ite_true]
    have hiN : (2 : ℝ) ^ i ≤ (N : ℝ) :=
      hlive.le.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
    have h := Targets.rB_bounds hn hg hiN
    exact ⟨h.1, h.2.1⟩

theorem floor_radius_bounds {r : ℝ} {n : ℕ} (h2 : 2 ≤ r) (hrn : r ≤ (n : ℝ)) :
    2 ≤ ⌊r⌋₊ ∧ ⌊r⌋₊ ≤ n ∧ r / 2 ≤ (⌊r⌋₊ : ℝ) ∧ (⌊r⌋₊ : ℝ) ≤ r := by
  have hle : (⌊r⌋₊ : ℝ) ≤ r := Nat.floor_le (by linarith)
  have hlt : r < (⌊r⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one r
  exact ⟨Nat.le_floor (by simpa using h2), Nat.floor_le_of_le hrn, by linarith, hle⟩

theorem radius_512_one (b : Bool) : U02CM.radius 512 b 1 = 64 := by
  have h512 : ((512 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = 64 := by
    rw [show ((512 : ℕ) : ℝ) = (8 : ℝ) ^ (3 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 8),
      show ((3 : ℕ) : ℝ) * ((2 : ℝ) / 3) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hf : (⌊((512 : ℕ) : ℝ) / 4⌋ : ℤ) = 128 := by
    rw [show ((512 : ℕ) : ℝ) / 4 = ((128 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  cases b with
  | false =>
    unfold U02CM.radius CollListMain.rg
    simp only [Bool.false_eq_true, ite_false, Real.one_rpow, mul_one, Real.sqrt_one, div_one, h512]
    have hc1 : (⌈(64 : ℝ)⌉ : ℤ) = 64 := by
      rw [show (64 : ℝ) = ((64 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
    have hc2 : (⌈((512 : ℕ) : ℝ)⌉ : ℤ) = 512 := by
      rw [show ((512 : ℕ) : ℝ) = ((512 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
    rw [hc1, hc2, hf]
    norm_num
  | true =>
    unfold U02CM.radius Targets.rB
    simp only [ite_true, Real.one_rpow, mul_one, h512]
    have hc1 : (⌈(64 : ℝ)⌉ : ℤ) = 64 := by
      rw [show (64 : ℝ) = ((64 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
    rw [hc1, hf]
    norm_num

theorem radius_1024_two_false : U02CM.radius 1024 false 2 = 128 := by
  have hprod : ((1024 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) = 128 := by
    rw [show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
      ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      show ((10 : ℕ) : ℝ) * ((2 : ℝ) / 3) + (1 : ℝ) / 3 = ((7 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    norm_num
  have hdiv : (128 : ℝ) ≤ ((1024 : ℕ) : ℝ) / Real.sqrt 2 := by
    rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    have hsq : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    push_cast
    linarith
  have hc1 : (⌈(128 : ℝ)⌉ : ℤ) = 128 := by
    rw [show (128 : ℝ) = ((128 : ℤ) : ℝ) by norm_num, Int.ceil_intCast]
  have hc2 : (128 : ℝ) ≤ ((⌈((1024 : ℕ) : ℝ) / Real.sqrt 2⌉ : ℤ) : ℝ) :=
    hdiv.trans (Int.le_ceil _)
  have hf : (⌊((1024 : ℕ) : ℝ) / 4⌋ : ℤ) = 256 := by
    rw [show ((1024 : ℕ) : ℝ) / 4 = ((256 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  unfold U02CM.radius CollListMain.rg
  simp only [Bool.false_eq_true, ite_false]
  rw [hprod, hc1, hf]
  rw [show ((128 : ℤ) : ℝ) = 128 by norm_num, show ((256 : ℤ) : ℝ) = 256 by norm_num]
  rw [min_eq_left hc2, min_eq_left (by norm_num : (128 : ℝ) ≤ 256)]

theorem pow_1024_rB_two :
    ((1024 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) * (2 : ℝ) ^ (-(1 : ℝ) / 3) = (2 : ℝ) ^ ((19 : ℝ) / 3) := by
  rw [show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
    ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  congr 1
  norm_num

theorem radius_1024_two_true_ge : (64 : ℝ) ≤ U02CM.radius 1024 true 2 := by
  unfold U02CM.radius Targets.rB
  simp only [ite_true]
  rw [pow_1024_rB_two]
  have h1 : (64 : ℝ) ≤ (2 : ℝ) ^ ((19 : ℝ) / 3) := by
    rw [show (64 : ℝ) = (2 : ℝ) ^ ((6 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hf : (⌊((1024 : ℕ) : ℝ) / 4⌋ : ℤ) = 256 := by
    rw [show ((1024 : ℕ) : ℝ) / 4 = ((256 : ℤ) : ℝ) by norm_num, Int.floor_intCast]
  rw [hf]
  exact le_min (h1.trans (Int.le_ceil _)) (by norm_num)

theorem radius_1024_two_true_le : U02CM.radius 1024 true 2 ≤ 128 := by
  unfold U02CM.radius Targets.rB
  simp only [ite_true]
  rw [pow_1024_rB_two]
  have h1 : (2 : ℝ) ^ ((19 : ℝ) / 3) ≤ ((128 : ℤ) : ℝ) := by
    rw [show ((128 : ℤ) : ℝ) = (2 : ℝ) ^ ((7 : ℕ) : ℝ) by rw [Real.rpow_natCast]; norm_num]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  have hc : (⌈(2 : ℝ) ^ ((19 : ℝ) / 3)⌉ : ℤ) ≤ 128 := Int.ceil_le.mpr h1
  exact (min_le_left _ _).trans (by exact_mod_cast hc)

/-! ### Part 1: Function `f1 : Fin 512 → Fin 512` with one colliding pair -/

theorem cls_f1_zero : CollList.cls Finset.univ f1 0 = {0, 1} := by
  ext x
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  unfold f1
  by_cases hx : x = 1 <;> simp [hx]

theorem cls_f1_other_le_one {u : Fin 512} (hu0 : u ≠ 0) :
    (CollList.cls Finset.univ f1 u).card ≤ 1 := by
  have hsub : CollList.cls Finset.univ f1 u ⊆ {u} := by
    rw [Finset.subset_iff]
    intro x hx
    simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Finset.mem_singleton]
    unfold f1 at hx
    split_ifs at hx
    · exact absurd hx.symm hu0
    · exact hx
  exact (Finset.card_le_card hsub).trans (by simp)

theorem classes_f1 : CollList.classes Finset.univ f1 = {0} := by
  ext u
  rw [Targets.mem_classes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    by_contra hu0
    have := cls_f1_other_le_one hu0
    omega
  · rintro rfl
    refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by decide⟩, ?_⟩
    rw [cls_f1_zero, Finset.card_pair (by decide)]

theorem count_f1 : U02CM.count f1 = 1 := by
  unfold U02CM.count
  rw [classes_f1]
  simp

theorem mass_f1 : U02CM.mass f1 = 2 := by
  unfold U02CM.mass U02CM.size
  rw [classes_f1, Finset.sum_singleton, cls_f1_zero, Finset.card_pair (by decide)]
  norm_num

theorem pairs_f1 : U02CM.pairs f1 = 1 := by
  unfold U02CM.pairs CollListMain.pairCount
  rw [Finset.sum_eq_single (0 : Fin 512)]
  · rw [cls_f1_zero, Finset.card_pair (by decide)]
    norm_num
  · intro u _ hu0
    have hle := cls_f1_other_le_one hu0
    have hch : (CollList.cls Finset.univ f1 u).card.choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]
  · intro h0
    exact absurd (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, by decide⟩) h0

theorem Z_f1 : U02C2.Z f1 = 1 := by
  have h := U02CM.pairs_eq f1
  rw [pairs_f1] at h
  exact_mod_cast h.symm

theorem promised_f1 : U02C2.Promised 1 f1 := by
  refine ⟨?_, by rw [Z_f1]⟩
  intro c hc
  unfold U02C2.classes at hc
  simp only [Finset.mem_filter, Finset.mem_image] at hc
  obtain ⟨⟨u, _, rfl⟩, h2⟩ := hc
  have hcl : (Finset.univ.filter fun x => f1 x = u) = CollList.cls Finset.univ f1 u := by
    ext x; simp [CollList.cls]
  rw [hcl] at h2 ⊢
  by_cases hu0 : u = 0
  · subst hu0
    rw [cls_f1_zero, Finset.card_pair (by decide)]
  · have := cls_f1_other_le_one hu0
    omega

theorem live_512_zero (b : Bool) : (2 : ℝ) ^ (0 : ℕ) < U02CM.cutoff 512 b := by
  rw [pow_zero]
  cases b with
  | false =>
    change (1 : ℝ) < ((512 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    exact Real.one_lt_rpow (by norm_num) (by norm_num)
  | true =>
    change (1 : ℝ) < Real.sqrt ((512 : ℕ) : ℝ)
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

/-- Stage history for `f1` with one stage, one search attempt on `univ`,
subset size `⌊radius 512 b 1⌋₊`, two deleted elements, and no resets. -/
def hist1 (b : Bool) : U02CM.History f1 b :=
  have hr : 2 ≤ U02CM.radius 512 b 1 ∧ U02CM.radius 512 b 1 ≤ (512 : ℝ) / 4 := by
    simpa [pow_zero] using radius_bounds (N := 512) (i := 0) (b := b) le_rfl (live_512_zero b)
  have hfl : 2 ≤ ⌊U02CM.radius 512 b 1⌋₊ ∧
      ⌊U02CM.radius 512 b 1⌋₊ ≤ (Finset.univ : Finset (Fin 512)).card ∧
      U02CM.radius 512 b 1 / 2 ≤ (⌊U02CM.radius 512 b 1⌋₊ : ℝ) ∧
      (⌊U02CM.radius 512 b 1⌋₊ : ℝ) ≤ U02CM.radius 512 b 1 :=
    floor_radius_bounds hr.1 (by simp; linarith [hr.2])
  { large := le_rfl
    last := 0
    live := live_512_zero b
    advance := by intro i hi; omega
    attempts := fun _ => 1
    probes := fun _ _ => ⟨Finset.univ, ⌊U02CM.radius 512 b 1⌋₊, hfl.1, hfl.2.1⟩
    progress := by
      intro i hi j hj
      have hj0 : j = 0 := by omega
      subst hj0
      simp [classes_f1]
    sizeRange := by
      intro i hi j _
      have hi0 : i = 0 := by omega
      subst hi0
      simpa [pow_zero] using hfl.2.2
    resets := fun _ => 0
    deleted := fun _ => 2
    shrink := by
      intro i _
      simp
    distinct := by
      rw [mass_f1]
      simp
    scan := false
    stop := by simp }

/-- Deterministic regular path on `f1` with one successful search. -/
def run1 (b : Bool) (_ : Unit) : U02CM.Path f1 b :=
  .regular (hist1 b)

theorem no_fault_run1 (b : Bool) :
    U02CM.Chernoff (Measure.dirac ()) 512 (U02CM.fault (run1 b)) := by
  intro i _
  have he : U02CM.fault (run1 b) i = ∅ := by ext; exact Iff.rfl
  rw [he, measureReal_empty]
  exact (Real.exp_pos _).le

/-- Non-vacuity of `U02CM.theorem1` on `f1`, which has `K = 1` colliding pair
and a non-empty stage search. -/
theorem theorem1_content_coll :
    U02CM.pairs f1 = 1 ∧ U02CM.count f1 = 1 ∧ U02CM.mass f1 = 2 ∧
    U02CM.Radix (U02CM.samplePrices 1) 512 512 0 0 ∧
    U02CM.WalkIterate (U02CM.samplePrices 1) ∧
    U02CM.Grover (U02CM.samplePrices 1) 512 512 0 0 ∧
    U02CM.Chernoff (Measure.dirac ()) 512 (U02CM.fault (run1 false)) ∧
    U02CM.Chernoff (Measure.dirac ()) 512 (U02CM.fault (run1 true)) ∧
    (∫ ω, U02CM.time (U02CM.samplePrices 1) false (run1 false ω) ∂Measure.dirac ()) ≤
      U02CM.overhead 512 512 0 0 * BA 512 (U02CM.pairs f1) (U02CM.roots f1 false) ∧
    (∫ ω, U02CM.time (U02CM.samplePrices 1) false (run1 true ω) ∂Measure.dirac ()) ≤
      U02CM.overhead 512 512 0 0 * BB 512 (U02CM.count f1) (U02CM.roots f1 false) ∧
    U02CM.alternate (Measure.dirac ()) (Measure.dirac ())
      (fun ω => U02CM.time (U02CM.samplePrices 1) false (run1 false ω))
      (fun ω => U02CM.time (U02CM.samplePrices 1) false (run1 true ω)) ≤
      48 * (U02CM.overhead 512 512 0 0 *
        min (U02CM.target f1 false false) (U02CM.target f1 true false)) := by
  have hr : U02CM.Radix (U02CM.samplePrices 1) 512 512 0 0 := by
    norm_num [U02CM.Radix, U02CM.U0, U02CM.samplePrices, U02CM.Meter.time]
  have hw : U02CM.WalkIterate (U02CM.samplePrices 1) := le_rfl
  have hg : U02CM.Grover (U02CM.samplePrices 1) 512 512 0 0 := by
    norm_num [U02CM.Grover, U02CM.U0, U02CM.samplePrices, U02CM.Meter.time]
  have ht := U02CM.theorem1 (Measure.dirac ()) (Measure.dirac ()) (run1 false) (run1 true)
    false (by norm_num) (by simp) hr hw hg (no_fault_run1 false) (no_fault_run1 true)
  exact ⟨pairs_f1, count_f1, mass_f1, hr, hw, hg, no_fault_run1 false, no_fault_run1 true,
    ht.1, ht.2.1, ht.2.2⟩

/-- Non-vacuity of `U02CM.corollary2` on `f1` with `U02C2.Promised 1 f1`. -/
theorem corollary2_content_coll :
    U02C2.Promised 1 f1 ∧
    U02C2.ZeroQuery U02C2.fullModel ∧
    U02C2.LiuZhandry U02C2.fullModel (1 / 3) ∧
    (∫ ω, U02CM.queries (U02CM.samplePrices 1) true (run1 false ω) ∂Measure.dirac ()) ≤
      4 * U02CM.overhead 512 512 0 0 * U02CM.scale 512 1 ∧
    (∫ ω, U02CM.time (U02CM.samplePrices 1) true (run1 false ω) ∂Measure.dirac ()) ≤
      4 * U02CM.overhead 512 512 0 0 * U02CM.scale 512 1 ∧
    U02C2.Cor2Lower U02C2.fullModel := by
  have hk : ((1 : ℕ) : ℝ) ≤ ((512 : ℕ) : ℝ) ^ ((2 : ℝ) / 5) := by
    rw [Nat.cast_one]
    exact Real.one_le_rpow (by norm_num) (by norm_num)
  have hc := U02CM.corollary2 (Measure.dirac ()) (run1 false) (by norm_num) le_rfl hk promised_f1
    theorem1_content_coll.2.2.2.1 theorem1_content_coll.2.2.2.2.1 theorem1_content_coll.2.2.2.2.2.1
    (no_fault_run1 false) U02C2.zero_fullModel U02C2.LZ_fullModel
  exact ⟨promised_f1, U02C2.zero_fullModel, U02C2.LZ_fullModel, hc.1, hc.2.1, hc.2.2⟩

/-! ### Part 2: Function `f2 : Fin 1024 → Fin 1024` (mass 7) and reset-bearing `f2_reset` (mass 68) -/

private theorem v0 : (0 : Fin 1024).val = 0 := rfl
private theorem v1 : (1 : Fin 1024).val = 1 := rfl
private theorem v2 : (2 : Fin 1024).val = 2 := rfl
private theorem v3 : (3 : Fin 1024).val = 3 := rfl
private theorem v4 : (4 : Fin 1024).val = 4 := rfl
private theorem v5 : (5 : Fin 1024).val = 5 := rfl
private theorem v6 : (6 : Fin 1024).val = 6 := rfl
private theorem v64 : (64 : Fin 1024).val = 64 := rfl
private theorem v65 : (65 : Fin 1024).val = 65 := rfl
private theorem v66 : (66 : Fin 1024).val = 66 := rfl
private theorem v67 : (67 : Fin 1024).val = 67 := rfl

private theorem fin1024_ne {a b : Fin 1024} (h : a.val ≠ b.val) : a ≠ b :=
  fun hab => h (congrArg Fin.val hab)

private theorem f2_val (x : Fin 1024) :
    (f2 x).val =
      if x.val = 1 ∨ x.val = 2 then 0
      else if x.val = 4 then 3
      else if x.val = 6 then 5
      else x.val := by
  unfold f2
  simp only [Fin.ext_iff, v1, v2, v4, v6]
  split_ifs <;> rfl

private theorem card_34 : ({3, 4} : Finset (Fin 1024)).card = 2 :=
  Finset.card_pair (fin1024_ne (by rw [v3, v4]; omega))

private theorem card_56 : ({5, 6} : Finset (Fin 1024)).card = 2 :=
  Finset.card_pair (fin1024_ne (by rw [v5, v6]; omega))

private theorem card_35 : ({3, 5} : Finset (Fin 1024)).card = 2 :=
  Finset.card_pair (fin1024_ne (by rw [v3, v5]; omega))

private theorem card_012 : ({0, 1, 2} : Finset (Fin 1024)).card = 3 := by
  have h0 : (0 : Fin 1024) ∉ ({1, 2} : Finset (Fin 1024)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v1, v2]
    omega
  rw [Finset.card_insert_of_notMem h0, Finset.card_pair (fin1024_ne (by rw [v1, v2]; omega))]

private theorem card_035 : ({0, 3, 5} : Finset (Fin 1024)).card = 3 := by
  have h0 : (0 : Fin 1024) ∉ ({3, 5} : Finset (Fin 1024)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v3, v5]
    omega
  rw [Finset.card_insert_of_notMem h0, card_35]

private theorem card_01234 : ({0, 1, 2, 3, 4} : Finset (Fin 1024)).card = 5 := by
  have h0 : (0 : Fin 1024) ∉ ({1, 2, 3, 4} : Finset (Fin 1024)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v1, v2, v3, v4]
    omega
  have h1 : (1 : Fin 1024) ∉ ({2, 3, 4} : Finset (Fin 1024)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v1, v2, v3, v4]
    omega
  have h2 : (2 : Fin 1024) ∉ ({3, 4} : Finset (Fin 1024)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v2, v3, v4]
    omega
  rw [Finset.card_insert_of_notMem h0, Finset.card_insert_of_notMem h1,
    Finset.card_insert_of_notMem h2, card_34]

private theorem card_64_65 : ({64, 65} : Finset (Fin 1024)).card = 2 :=
  Finset.card_pair (fin1024_ne (by rw [v64, v65]; omega))

private theorem card_66_67 : ({66, 67} : Finset (Fin 1024)).card = 2 :=
  Finset.card_pair (fin1024_ne (by rw [v66, v67]; omega))

private theorem card_64_66 : ({64, 66} : Finset (Fin 1024)).card = 2 :=
  Finset.card_pair (fin1024_ne (by rw [v64, v66]; omega))

private theorem card_0_64_66 : ({0, 64, 66} : Finset (Fin 1024)).card = 3 := by
  have h0 : (0 : Fin 1024) ∉ ({64, 66} : Finset (Fin 1024)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v64, v66]
    omega
  rw [Finset.card_insert_of_notMem h0, card_64_66]

theorem cls_f2_zero : CollList.cls Finset.univ f2 0 = {0, 1, 2} := by
  ext x
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [Fin.ext_iff, f2_val, v0, v1, v2]
  by_cases h1 : x.val = 1
  · simp [h1]
  · by_cases h2 : x.val = 2
    · simp [h2]
    · by_cases h4 : x.val = 4
      · simp [h4]
      · by_cases h6 : x.val = 6
        · simp [h6]
        · simp [h1, h2, h4, h6]

theorem cls_f2_three : CollList.cls Finset.univ f2 3 = {3, 4} := by
  ext x
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [Fin.ext_iff, f2_val, v3, v4]
  by_cases h1 : x.val = 1
  · simp [h1]
  · by_cases h2 : x.val = 2
    · simp [h2]
    · by_cases h4 : x.val = 4
      · simp [h4]
      · by_cases h6 : x.val = 6
        · simp [h6]
        · simp [h1, h2, h4, h6]

theorem cls_f2_five : CollList.cls Finset.univ f2 5 = {5, 6} := by
  ext x
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [Fin.ext_iff, f2_val, v5, v6]
  by_cases h1 : x.val = 1
  · simp [h1]
  · by_cases h2 : x.val = 2
    · simp [h2]
    · by_cases h4 : x.val = 4
      · simp [h4]
      · by_cases h6 : x.val = 6
        · simp [h6]
        · simp [h1, h2, h4, h6]

theorem cls_f2_other_le_one {u : Fin 1024} (h0 : u ≠ 0) (h3 : u ≠ 3) (h5 : u ≠ 5) :
    (CollList.cls Finset.univ f2 u).card ≤ 1 := by
  have hu0 : u.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hu3 : u.val ≠ 3 := fun h => h3 (Fin.ext h)
  have hu5 : u.val ≠ 5 := fun h => h5 (Fin.ext h)
  have hsub : CollList.cls Finset.univ f2 u ⊆ {u} := by
    rw [Finset.subset_iff]
    intro x hx
    simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, f2_val] at hx ⊢
    split_ifs at hx <;> omega
  exact (Finset.card_le_card hsub).trans (by simp)

theorem classes_f2 : CollList.classes Finset.univ f2 = {0, 3, 5} := by
  ext u
  rw [Targets.mem_classes_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    by_contra hnot
    push Not at hnot
    have := cls_f2_other_le_one hnot.1 hnot.2.1 hnot.2.2
    omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext (by rw [f2_val]; rfl)⟩, ?_⟩
      rw [cls_f2_zero, card_012]; omega
    · refine ⟨Finset.mem_image.mpr ⟨3, Finset.mem_univ _, Fin.ext (by rw [f2_val]; rfl)⟩, ?_⟩
      rw [cls_f2_three, card_34]
    · refine ⟨Finset.mem_image.mpr ⟨5, Finset.mem_univ _, Fin.ext (by rw [f2_val]; rfl)⟩, ?_⟩
      rw [cls_f2_five, card_56]

theorem classes_D2_two : CollList.classes D2_two f2 = {3, 5} := by
  ext u
  rw [Targets.mem_classes_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    rw [D2_two, cls_sdiff] at hcard
    by_cases h0 : u = 0
    · subst h0
      rw [cls_f2_zero, Finset.sdiff_self] at hcard
      simp at hcard
    · by_cases h3 : u = 3
      · exact Or.inl h3
      · by_cases h5 : u = 5
        · exact Or.inr h5
        · have hle := (Finset.card_le_card
            (Finset.sdiff_subset (s := CollList.cls Finset.univ f2 u) (t := {0, 1, 2}))).trans
            (cls_f2_other_le_one h0 h3 h5)
          omega
  · rintro (rfl | rfl)
    · refine ⟨Finset.mem_image.mpr ⟨3, by
          simp only [D2_two, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v1, v2, v3]
          omega, Fin.ext (by rw [f2_val]; rfl)⟩, ?_⟩
      have hsd : ({3, 4} : Finset (Fin 1024)) \ {0, 1, 2} = {3, 4} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, v0, v1, v2, v3, v4]
        exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
      rw [D2_two, cls_sdiff, cls_f2_three, hsd, card_34]
    · refine ⟨Finset.mem_image.mpr ⟨5, by
          simp only [D2_two, Finset.mem_sdiff, Finset.mem_univ, true_and,
            Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v1, v2, v5]
          omega, Fin.ext (by rw [f2_val]; rfl)⟩, ?_⟩
      have hsd : ({5, 6} : Finset (Fin 1024)) \ {0, 1, 2} = {5, 6} := by
        ext x
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
          Fin.ext_iff, v0, v1, v2, v5, v6]
        exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
      rw [D2_two, cls_sdiff, cls_f2_five, hsd, card_56]

theorem classes_D2_one : CollList.classes D2_one f2 = {5} := by
  ext u
  rw [Targets.mem_classes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    rw [D2_one, cls_sdiff] at hcard
    by_cases h0 : u = 0
    · subst h0
      rw [cls_f2_zero] at hcard
      have hemp : ({0, 1, 2} : Finset (Fin 1024)) \ {0, 1, 2, 3, 4} = ∅ := by
        rw [Finset.sdiff_eq_empty_iff_subset]
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl | rfl <;> simp
      rw [hemp] at hcard; simp at hcard
    · by_cases h3 : u = 3
      · subst h3
        rw [cls_f2_three] at hcard
        have hemp : ({3, 4} : Finset (Fin 1024)) \ {0, 1, 2, 3, 4} = ∅ := by
          rw [Finset.sdiff_eq_empty_iff_subset]
          intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
          rcases hx with rfl | rfl <;> simp
        rw [hemp] at hcard; simp at hcard
      · by_cases h5 : u = 5
        · exact h5
        · have hle := (Finset.card_le_card
            (Finset.sdiff_subset (s := CollList.cls Finset.univ f2 u) (t := {0, 1, 2, 3, 4}))).trans
            (cls_f2_other_le_one h0 h3 h5)
          omega
  · rintro rfl
    refine ⟨Finset.mem_image.mpr ⟨5, by
        simp only [D2_one, Finset.mem_sdiff, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v1, v2, v3, v4, v5]
        omega, Fin.ext (by rw [f2_val]; rfl)⟩, ?_⟩
    have hsd : ({5, 6} : Finset (Fin 1024)) \ {0, 1, 2, 3, 4} = {5, 6} := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
        Fin.ext_iff, v0, v1, v2, v3, v4, v5, v6]
      exact ⟨And.left, fun h => ⟨h, by omega⟩⟩
    rw [D2_one, cls_sdiff, cls_f2_five, hsd, card_56]

theorem count_f2 : U02CM.count f2 = 3 := by
  unfold U02CM.count
  rw [classes_f2, card_035]
  norm_num

theorem mass_f2 : U02CM.mass f2 = 7 := by
  unfold U02CM.mass U02CM.size
  rw [classes_f2,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v3, v5]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton, Fin.ext_iff, v3, v5]; omega),
    Finset.sum_singleton, cls_f2_zero, cls_f2_three, cls_f2_five,
    card_012, card_34, card_56]
  norm_num

theorem pairs_f2 : U02CM.pairs f2 = 5 := by
  unfold U02CM.pairs CollListMain.pairCount
  have hsub : ({0, 3, 5} : Finset (Fin 1024)) ⊆ Finset.univ.image f2 := by
    rw [Finset.subset_iff]
    intro u hu
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext (by rw [f2_val]; rfl)⟩
    · exact Finset.mem_image.mpr ⟨3, Finset.mem_univ _, Fin.ext (by rw [f2_val]; rfl)⟩
    · exact Finset.mem_image.mpr ⟨5, Finset.mem_univ _, Fin.ext (by rw [f2_val]; rfl)⟩
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v3, v5]; omega),
      Finset.sum_insert (by simp only [Finset.mem_singleton, Fin.ext_iff, v3, v5]; omega),
      Finset.sum_singleton, cls_f2_zero, cls_f2_three, cls_f2_five,
      card_012, card_34, card_56]
    have hch3 : (3 : ℕ).choose 2 = 3 := by decide
    have hch2 : (2 : ℕ).choose 2 = 1 := by decide
    rw [hch3, hch2]
    norm_num
  · intro u _ hu
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hu
    have hle := cls_f2_other_le_one hu.1 hu.2.1 hu.2.2
    have hch : (CollList.cls Finset.univ f2 u).card.choose 2 = 0 :=
      Nat.choose_eq_zero_of_lt (by omega)
    simp [hch]

/-- Because `mass f2 = 7` while `radius 1024 b 2 / 2 ≥ 32`, no `History` for
`f2` with `1 ≤ last` can have a reset at stage `1`. -/
theorem f2_no_reset (b : Bool) (H : U02CM.History f2 b) (h1 : 1 ≤ H.last) :
    H.resets 1 = 0 := by
  by_contra hne
  have hge1 : (1 : ℝ) ≤ (H.resets 1 : ℝ) := by exact_mod_cast (by omega : 1 ≤ H.resets 1)
  have hr : (64 : ℝ) ≤ U02CM.radius 1024 b 2 := by
    cases b with
    | false => rw [radius_1024_two_false]; norm_num
    | true => exact radius_1024_two_true_ge
  have hr2 : (32 : ℝ) ≤ U02CM.radius 1024 b 2 / 2 := by
    have hdiv : (64 : ℝ) / 2 ≤ U02CM.radius 1024 b 2 / 2 :=
      div_le_div_of_nonneg_right hr (by norm_num)
    exact (by norm_num : (32 : ℝ) ≤ (64 : ℝ) / 2).trans hdiv
  have hsh := H.shrink 1 h1
  rw [pow_one] at hsh
  have hdel : (32 : ℝ) ≤ (H.deleted 1 : ℝ) := by
    have h1r : (1 : ℝ) * 32 ≤ (H.resets 1 : ℝ) * (U02CM.radius 1024 b 2 / 2) :=
      mul_le_mul hge1 hr2 (by norm_num) (Nat.cast_nonneg _)
    rw [one_mul] at h1r
    exact h1r.trans hsh
  have hmem : 1 ∈ Finset.range (H.last + 1) := Finset.mem_range.mpr (by omega)
  have hle : (H.deleted 1 : ℝ) ≤ ∑ i ∈ Finset.range (H.last + 1), (H.deleted i : ℝ) :=
    Finset.single_le_sum (f := fun i => (H.deleted i : ℝ)) (fun _ _ => Nat.cast_nonneg _) hmem
  have hdist := H.distinct
  rw [mass_f2] at hdist
  linarith

theorem f2_reset_impossible (b : Bool) :
    ¬ ∃ H : U02CM.History f2 b, H.last = 1 ∧ H.resets 1 = 1 := by
  rintro ⟨H, hlast, hres⟩
  have h0 := f2_no_reset b H (by omega)
  omega

theorem live_1024_one (b : Bool) : (2 : ℝ) ^ (1 : ℕ) < U02CM.cutoff 1024 b := by
  rw [pow_one]
  cases b with
  | false =>
    change (2 : ℝ) < ((1024 : ℕ) : ℝ) ^ ((2 : ℝ) / 3)
    have h1024 : ((1024 : ℕ) : ℝ) ^ ((2 : ℝ) / 3) = (2 : ℝ) ^ ((20 : ℝ) / 3) := by
      rw [show ((1024 : ℕ) : ℝ) = (2 : ℝ) ^ (10 : ℕ) by norm_num,
        ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      norm_num
    rw [h1024]
    calc
      (2 : ℝ) = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ < (2 : ℝ) ^ ((20 : ℝ) / 3) :=
        Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  | true =>
    change (2 : ℝ) < Real.sqrt ((1024 : ℕ) : ℝ)
    exact Real.lt_sqrt_of_sq_lt (by norm_num)

theorem card_D2_two : D2_two.card = 1021 := by
  unfold D2_two
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_012]

theorem card_D2_one : D2_one.card = 1019 := by
  unfold D2_one
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_01234]

/-- Two-stage history for `f2` with `last = 1`, `attempts 0 = 2`,
`attempts 1 = 3`, strict progress through domains with `1`, `2`, `3`
classes, and `resets = 0` (the unique value compatible with `mass f2 = 7`). -/
def hist2 (b : Bool) : U02CM.History f2 b :=
  let mkDom : ℕ → Finset (Fin 1024) := fun j =>
    if j = 0 then D2_one else if j = 1 then D2_two else Finset.univ
  have hcard : ∀ j, 1019 ≤ (mkDom j).card := by
    intro j
    dsimp only [mkDom]
    split_ifs
    · rw [card_D2_one]
    · rw [card_D2_two]; omega
    · rw [Finset.card_univ, Fintype.card_fin]; omega
  have hrad : ∀ i ≤ 1, 2 ≤ U02CM.radius 1024 b ((2 : ℝ) ^ i) ∧
      U02CM.radius 1024 b ((2 : ℝ) ^ i) ≤ (1024 : ℝ) / 4 := by
    intro i hi
    have hli : (2 : ℝ) ^ i < U02CM.cutoff 1024 b :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi).trans_lt (live_1024_one b)
    exact radius_bounds (N := 1024) (by omega) hli
  { large := by omega
    last := 1
    live := live_1024_one b
    advance := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      left
      refine ⟨CollList.classes Finset.univ f2, Subset.rfl, ?_⟩
      rw [classes_f2, card_035]
      norm_num
    attempts := fun i => if i = 0 then 2 else 3
    probes := fun i j =>
      if hi : i ≤ 1 then
        ⟨mkDom j, ⌊U02CM.radius 1024 b ((2 : ℝ) ^ i)⌋₊,
          (floor_radius_bounds (hrad i hi).1 (by
            have := hcard j
            have : (1019 : ℝ) ≤ ((mkDom j).card : ℝ) := by exact_mod_cast this
            linarith [(hrad i hi).2])).1,
          (floor_radius_bounds (hrad i hi).1 (by
            have := hcard j
            have : (1019 : ℝ) ≤ ((mkDom j).card : ℝ) := by exact_mod_cast this
            linarith [(hrad i hi).2])).2.1⟩
      else
        ⟨Finset.univ, 2, le_rfl, by simp⟩
    progress := by
      intro i hi j hj
      have hmin : j < (if i = 0 then 2 else 3) := lt_of_lt_of_le hj (min_le_left _ _)
      have hj3 : j < 3 := by split_ifs at hmin <;> omega
      interval_cases j
      · simp [hi, mkDom, classes_D2_one]
      · simp [hi, mkDom, classes_D2_one, classes_D2_two]
      · simp [hi, mkDom, classes_D2_two, classes_f2]
    sizeRange := by
      intro i hi j _
      simp only [dite_eq_left hi]
      have hfl := floor_radius_bounds (hrad i hi).1 (by
        have := hcard j
        have : (1019 : ℝ) ≤ ((mkDom j).card : ℝ) := by exact_mod_cast this
        linarith [(hrad i hi).2])
      exact hfl.2.2
    resets := fun _ => 0
    deleted := fun i => if i = 1 then 7 else 0
    shrink := by
      intro i _
      simp only [Nat.cast_zero, zero_mul]
      exact Nat.cast_nonneg _
    distinct := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, mass_f2]
      have h0 : (if (0 : ℕ) = 1 then 7 else 0) = 0 := by decide
      have h1 : (if (1 : ℕ) = 1 then 7 else 0) = 7 := by decide
      rw [h0, h1]
      norm_num
    scan := false
    stop := by simp }

/-- Deterministic regular path on `f2`. -/
def run2 (b : Bool) (_ : Unit) : U02CM.Path f2 b :=
  .regular (hist2 b)

theorem no_fault_run2 (b : Bool) :
    U02CM.Chernoff (Measure.dirac ()) 1024 (U02CM.fault (run2 b)) := by
  intro i _
  have he : U02CM.fault (run2 b) i = ∅ := by ext; exact Iff.rfl
  rw [he, measureReal_empty]
  exact (Real.exp_pos _).le

theorem theorem1_content_f2 :
    U02CM.pairs f2 = 5 ∧ U02CM.count f2 = 3 ∧ U02CM.mass f2 = 7 ∧
    U02CM.alternate (Measure.dirac ()) (Measure.dirac ())
      (fun ω => U02CM.time (U02CM.samplePrices 1) false (run2 false ω))
      (fun ω => U02CM.time (U02CM.samplePrices 1) false (run2 true ω)) ≤
      48 * (U02CM.overhead 1024 1024 0 0 *
        min (U02CM.target f2 false false) (U02CM.target f2 true false)) := by
  have hr : U02CM.Radix (U02CM.samplePrices 1) 1024 1024 0 0 := by
    norm_num [U02CM.Radix, U02CM.U0, U02CM.samplePrices, U02CM.Meter.time]
  have hw : U02CM.WalkIterate (U02CM.samplePrices 1) := le_rfl
  have hg : U02CM.Grover (U02CM.samplePrices 1) 1024 1024 0 0 := by
    norm_num [U02CM.Grover, U02CM.U0, U02CM.samplePrices, U02CM.Meter.time]
  exact ⟨pairs_f2, count_f2, mass_f2,
    (U02CM.theorem1 (Measure.dirac ()) (Measure.dirac ()) (run2 false) (run2 true)
      false (by norm_num) (by simp) hr hw hg (no_fault_run2 false) (no_fault_run2 true)).2.2⟩

/-! #### Function `f2_reset` supporting `resets 1 = 1` with `deleted 1 ≥ r / 2` -/

private theorem f2_reset_val (x : Fin 1024) :
    (f2_reset x).val =
      if x.val < 64 then 0
      else if x.val = 65 then 64
      else if x.val = 67 then 66
      else x.val := by
  unfold f2_reset
  simp only [Fin.ext_iff, v65, v67]
  split_ifs <;> rfl

theorem mem_S64 (x : Fin 1024) : x ∈ S64 ↔ x.val < 64 := by
  unfold S64
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨y, rfl⟩
    exact y.isLt
  · intro hx
    exact ⟨⟨x.val, hx⟩, Fin.ext rfl⟩

theorem card_S64 : S64.card = 64 := by
  unfold S64
  rw [Finset.card_image_of_injective Finset.univ (Fin.castLE_injective _),
    Finset.card_univ, Fintype.card_fin]

theorem cls_f2_reset_zero : CollList.cls Finset.univ f2_reset 0 = S64 := by
  ext x
  rw [mem_S64]
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and]
  simp only [Fin.ext_iff, f2_reset_val, v0]
  by_cases hlt : x.val < 64
  · simp [hlt]
  · by_cases h65 : x.val = 65
    · simp [h65]
    · by_cases h67 : x.val = 67
      · simp [h67]
      · have hne0 : x.val ≠ 0 := by omega
        simp [hlt, h65, h67, hne0]

theorem cls_f2_reset_64 : CollList.cls Finset.univ f2_reset 64 = {64, 65} := by
  ext x
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [Fin.ext_iff, f2_reset_val, v64, v65]
  by_cases hlt : x.val < 64
  · have hne1 : x.val ≠ 64 := by omega
    have hne2 : x.val ≠ 65 := by omega
    simp [hlt, hne1, hne2]
  · by_cases h65 : x.val = 65
    · simp [h65]
    · by_cases h67 : x.val = 67
      · simp [h67]
      · simp [hlt, h65, h67]

theorem cls_f2_reset_66 : CollList.cls Finset.univ f2_reset 66 = {66, 67} := by
  ext x
  simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  simp only [Fin.ext_iff, f2_reset_val, v66, v67]
  by_cases hlt : x.val < 64
  · have hne1 : x.val ≠ 66 := by omega
    have hne2 : x.val ≠ 67 := by omega
    simp [hlt, hne1, hne2]
  · by_cases h65 : x.val = 65
    · simp [h65]
    · by_cases h67 : x.val = 67
      · simp [h67]
      · simp [hlt, h65, h67]

theorem cls_f2_reset_other_le_one {u : Fin 1024} (h0 : u ≠ 0) (h64 : u ≠ 64) (h66 : u ≠ 66) :
    (CollList.cls Finset.univ f2_reset u).card ≤ 1 := by
  have hu0 : u.val ≠ 0 := fun h => h0 (Fin.ext h)
  have hu64 : u.val ≠ 64 := fun h => h64 (Fin.ext h)
  have hu66 : u.val ≠ 66 := fun h => h66 (Fin.ext h)
  have hsub : CollList.cls Finset.univ f2_reset u ⊆ {u} := by
    rw [Finset.subset_iff]
    intro x hx
    simp only [CollList.cls, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Fin.ext_iff, f2_reset_val] at hx ⊢
    split_ifs at hx <;> omega
  exact (Finset.card_le_card hsub).trans (by simp)

theorem classes_f2_reset : CollList.classes Finset.univ f2_reset = {0, 64, 66} := by
  ext u
  rw [Targets.mem_classes_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    by_contra hnot
    push Not at hnot
    have := cls_f2_reset_other_le_one hnot.1 hnot.2.1 hnot.2.2
    omega
  · rintro (rfl | rfl | rfl)
    · refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_univ _, Fin.ext (by rw [f2_reset_val]; rfl)⟩, ?_⟩
      rw [cls_f2_reset_zero, card_S64]; omega
    · refine ⟨Finset.mem_image.mpr ⟨64, Finset.mem_univ _, Fin.ext (by rw [f2_reset_val]; rfl)⟩, ?_⟩
      rw [cls_f2_reset_64, card_64_65]
    · refine ⟨Finset.mem_image.mpr ⟨66, Finset.mem_univ _, Fin.ext (by rw [f2_reset_val]; rfl)⟩, ?_⟩
      rw [cls_f2_reset_66, card_66_67]

theorem sdiff_64_S64 : ({64, 65} : Finset (Fin 1024)) \ S64 = {64, 65} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_S64,
    Fin.ext_iff, v64, v65]
  exact ⟨And.left, fun h => ⟨h, by omega⟩⟩

theorem sdiff_66_S64 : ({66, 67} : Finset (Fin 1024)) \ S64 = {66, 67} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, mem_S64,
    Fin.ext_iff, v66, v67]
  exact ⟨And.left, fun h => ⟨h, by omega⟩⟩

theorem sdiff_66_S64_64 :
    ({66, 67} : Finset (Fin 1024)) \ (S64 ∪ {64, 65}) = {66, 67} := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, mem_S64,
    Fin.ext_iff, v64, v65, v66, v67]
  exact ⟨And.left, fun h => ⟨h, by omega⟩⟩

theorem classes_D2r_two : CollList.classes D2r_two f2_reset = {64, 66} := by
  ext u
  rw [Targets.mem_classes_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    rw [D2r_two, cls_sdiff] at hcard
    by_cases h0 : u = 0
    · subst h0
      rw [cls_f2_reset_zero, Finset.sdiff_self] at hcard
      simp at hcard
    · by_cases h64 : u = 64
      · exact Or.inl h64
      · by_cases h66 : u = 66
        · exact Or.inr h66
        · have hle := (Finset.card_le_card
            (Finset.sdiff_subset (s := CollList.cls Finset.univ f2_reset u) (t := S64))).trans
            (cls_f2_reset_other_le_one h0 h64 h66)
          omega
  · rintro (rfl | rfl)
    · refine ⟨Finset.mem_image.mpr ⟨64, by
          simp only [D2r_two, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_S64, v64]
          omega, Fin.ext (by rw [f2_reset_val]; rfl)⟩, ?_⟩
      rw [D2r_two, cls_sdiff, cls_f2_reset_64, sdiff_64_S64, card_64_65]
    · refine ⟨Finset.mem_image.mpr ⟨66, by
          simp only [D2r_two, Finset.mem_sdiff, Finset.mem_univ, true_and, mem_S64, v66]
          omega, Fin.ext (by rw [f2_reset_val]; rfl)⟩, ?_⟩
      rw [D2r_two, cls_sdiff, cls_f2_reset_66, sdiff_66_S64, card_66_67]

theorem classes_D2r_one : CollList.classes D2r_one f2_reset = {66} := by
  ext u
  rw [Targets.mem_classes_iff, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hcard⟩
    rw [D2r_one, cls_sdiff] at hcard
    by_cases h0 : u = 0
    · subst h0
      rw [cls_f2_reset_zero, Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_left] at hcard
      simp at hcard
    · by_cases h64 : u = 64
      · subst h64
        rw [cls_f2_reset_64, Finset.sdiff_eq_empty_iff_subset.mpr Finset.subset_union_right] at hcard
        simp at hcard
      · by_cases h66 : u = 66
        · exact h66
        · have hle := (Finset.card_le_card
            (Finset.sdiff_subset (s := CollList.cls Finset.univ f2_reset u)
              (t := S64 ∪ {64, 65}))).trans
            (cls_f2_reset_other_le_one h0 h64 h66)
          omega
  · rintro rfl
    refine ⟨Finset.mem_image.mpr ⟨66, by
        simp only [D2r_one, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_union,
          mem_S64, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v64, v65, v66]
        omega, Fin.ext (by rw [f2_reset_val]; rfl)⟩, ?_⟩
    rw [D2r_one, cls_sdiff, cls_f2_reset_66, sdiff_66_S64_64, card_66_67]

theorem mass_f2_reset : U02CM.mass f2_reset = 68 := by
  unfold U02CM.mass U02CM.size
  rw [classes_f2_reset,
    Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v0, v64, v66]; omega),
    Finset.sum_insert (by simp only [Finset.mem_singleton, Fin.ext_iff, v64, v66]; omega),
    Finset.sum_singleton, cls_f2_reset_zero, cls_f2_reset_64, cls_f2_reset_66,
    card_S64, card_64_65, card_66_67]
  norm_num

theorem card_D2r_two : D2r_two.card = 960 := by
  unfold D2r_two
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    card_S64]

theorem card_D2r_one : D2r_one.card = 958 := by
  have hdisj : Disjoint S64 ({64, 65} : Finset (Fin 1024)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    rw [mem_S64] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, v64, v65] at hx'
    omega
  unfold D2r_one
  rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
    Finset.card_union_of_disjoint hdisj, card_S64, card_64_65]

/-- Two-stage history for `f2_reset` with `last = 1`, `attempts 0 = 2`,
`attempts 1 = 3`, strict progress through domains with `1`, `2`, `3`
classes, `resets 1 = 1`, and `deleted 1 = 64 ≥ radius 1024 b 2 / 2`. -/
def hist2_reset (b : Bool) : U02CM.History f2_reset b :=
  let mkDom : ℕ → Finset (Fin 1024) := fun j =>
    if j = 0 then D2r_one else if j = 1 then D2r_two else Finset.univ
  have hcard : ∀ j, 958 ≤ (mkDom j).card := by
    intro j
    dsimp only [mkDom]
    split_ifs
    · rw [card_D2r_one]
    · rw [card_D2r_two]; omega
    · rw [Finset.card_univ, Fintype.card_fin]; omega
  have hrad : ∀ i ≤ 1, 2 ≤ U02CM.radius 1024 b ((2 : ℝ) ^ i) ∧
      U02CM.radius 1024 b ((2 : ℝ) ^ i) ≤ (1024 : ℝ) / 4 := by
    intro i hi
    have hli : (2 : ℝ) ^ i < U02CM.cutoff 1024 b :=
      (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi).trans_lt (live_1024_one b)
    exact radius_bounds (N := 1024) (by omega) hli
  { large := by omega
    last := 1
    live := live_1024_one b
    advance := by
      intro i hi
      have hi0 : i = 0 := by omega
      subst hi0
      left
      refine ⟨CollList.classes Finset.univ f2_reset, Subset.rfl, ?_⟩
      rw [classes_f2_reset, card_0_64_66]
      norm_num
    attempts := fun i => if i = 0 then 2 else 3
    probes := fun i j =>
      if hi : i ≤ 1 then
        ⟨mkDom j, ⌊U02CM.radius 1024 b ((2 : ℝ) ^ i)⌋₊,
          (floor_radius_bounds (hrad i hi).1 (by
            have := hcard j
            have : (958 : ℝ) ≤ ((mkDom j).card : ℝ) := by exact_mod_cast this
            linarith [(hrad i hi).2])).1,
          (floor_radius_bounds (hrad i hi).1 (by
            have := hcard j
            have : (958 : ℝ) ≤ ((mkDom j).card : ℝ) := by exact_mod_cast this
            linarith [(hrad i hi).2])).2.1⟩
      else
        ⟨Finset.univ, 2, le_rfl, by simp⟩
    progress := by
      intro i hi j hj
      have hmin : j < (if i = 0 then 2 else 3) := lt_of_lt_of_le hj (min_le_left _ _)
      have hj3 : j < 3 := by split_ifs at hmin <;> omega
      interval_cases j
      · simp [hi, mkDom, classes_D2r_one]
      · simp [hi, mkDom, classes_D2r_one, classes_D2r_two]
      · simp [hi, mkDom, classes_D2r_two, classes_f2_reset]
    sizeRange := by
      intro i hi j _
      simp only [dite_eq_left hi]
      have hfl := floor_radius_bounds (hrad i hi).1 (by
        have := hcard j
        have : (958 : ℝ) ≤ ((mkDom j).card : ℝ) := by exact_mod_cast this
        linarith [(hrad i hi).2])
      exact hfl.2.2
    resets := fun i => if i = 1 then 1 else 0
    deleted := fun i => if i = 1 then 64 else 0
    shrink := by
      intro i _
      by_cases hi1 : i = 1
      · subst hi1
        simp only [ite_true, Nat.cast_one, one_mul, pow_one]
        cases b with
        | false =>
          rw [radius_1024_two_false]
          norm_num
        | true =>
          have := radius_1024_two_true_le
          push_cast
          linarith
      · simp [hi1]
    distinct := by
      rw [Finset.sum_range_succ, Finset.sum_range_one, mass_f2_reset]
      have h0 : (if (0 : ℕ) = 1 then 64 else 0) = 0 := by decide
      have h1 : (if (1 : ℕ) = 1 then 64 else 0) = 64 := by decide
      rw [h0, h1]
      norm_num
    scan := false
    stop := by simp }

/-- Deterministic regular path on `f2_reset` with a stage-1 reset. -/
def run2_reset (b : Bool) (_ : Unit) : U02CM.Path f2_reset b :=
  .regular (hist2_reset b)

/-! ### Part 3: Fault event with positive mass satisfying `U02CM.Chernoff` -/

theorem faultProb_pos : 0 < faultProb := by
  unfold faultProb
  positivity

theorem faultProb_le_one : faultProb ≤ 1 := by
  unfold faultProb
  norm_num

instance faultMeasure_isProb : IsProbabilityMeasure faultMeasure := by
  constructor
  unfold faultMeasure
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    Measure.dirac_apply_of_mem (Set.mem_univ _),
    smul_eq_mul, smul_eq_mul, mul_one, mul_one,
    ← ENNReal.ofReal_add (by linarith [faultProb_le_one]) faultProb_pos.le,
    sub_add_cancel, ENNReal.ofReal_one]

theorem faultMeasure_true : faultMeasure.real ({true} : Set Bool) = faultProb := by
  rw [measureReal_def]
  unfold faultMeasure
  rw [Measure.add_apply, Measure.smul_apply, Measure.smul_apply,
    Measure.dirac_apply, Measure.dirac_apply,
    Set.indicator_of_notMem (by simp : (false : Bool) ∉ ({true} : Set Bool)),
    Set.indicator_of_mem (Set.mem_singleton true)]
  simp [ENNReal.toReal_ofReal faultProb_pos.le]

theorem faultProb_le_exp :
    faultProb ≤ Real.exp (-((1 / 1500 : ℝ) * (U02CM.reps 1024 : ℝ)) / 16) := by
  have hlog0 : 0 ≤ Real.log (1024 : ℝ) := Real.log_nonneg (by norm_num)
  have hceil : (⌈192000 * Real.log (1024 : ℝ)⌉₊ : ℝ) <
      192000 * Real.log (1024 : ℝ) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  have hreps : (U02CM.reps 1024 : ℝ) ≤ 192000 * Real.log (1024 : ℝ) + 2 := by
    unfold U02CM.reps
    push_cast
    linarith
  have hexp : -((8 : ℝ) * Real.log (1024 : ℝ) + 1 / 12000) ≤
      -((1 / 1500 : ℝ) * (U02CM.reps 1024 : ℝ)) / 16 := by
    have hmul : (1 / 1500 : ℝ) * (U02CM.reps 1024 : ℝ) / 16 ≤
        (1 / 1500 : ℝ) * (192000 * Real.log (1024 : ℝ) + 2) / 16 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hreps (by norm_num)) (by norm_num)
    have hring : (1 / 1500 : ℝ) * (192000 * Real.log (1024 : ℝ) + 2) / 16 =
        8 * Real.log (1024 : ℝ) + 1 / 12000 := by ring
    have hneg : -((1 / 1500 : ℝ) * (U02CM.reps 1024 : ℝ)) / 16 =
        -((1 / 1500 : ℝ) * (U02CM.reps 1024 : ℝ) / 16) := by ring
    linarith
  have h1 : Real.exp (-((8 : ℝ) * Real.log (1024 : ℝ))) = 1 / (1024 : ℝ) ^ 8 := by
    rw [show -((8 : ℝ) * Real.log (1024 : ℝ)) =
      -(((8 : ℕ) : ℝ) * Real.log (1024 : ℝ)) by norm_num,
      Real.exp_neg, Real.exp_nat_mul,
      Real.exp_log (by norm_num : (0 : ℝ) < (1024 : ℝ)), one_div]
  have h2 : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 12000 : ℝ)) := by
    have hadd := Real.add_one_le_exp (-(1 / 12000 : ℝ))
    linarith
  calc
    faultProb = (1 / (1024 : ℝ) ^ 8) * (1 / 2) := by unfold faultProb; ring
    _ ≤ Real.exp (-((8 : ℝ) * Real.log (1024 : ℝ))) * Real.exp (-(1 / 12000 : ℝ)) := by
      rw [h1]
      exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = Real.exp (-((8 : ℝ) * Real.log (1024 : ℝ) + 1 / 12000)) := by
      rw [neg_add, Real.exp_add]
    _ ≤ Real.exp (-((1 / 1500 : ℝ) * (U02CM.reps 1024 : ℝ)) / 16) :=
      Real.exp_le_exp.mpr hexp

/-- Random path on `Bool`: regular on `false`, failed at slot `0` on `true`. -/
def faultPath (b : Bool) : Bool → U02CM.Path f2 b
  | false => .regular (hist2 b)
  | true => .failed (by norm_num) ⟨0, by norm_num⟩

theorem fault_faultPath_zero (b : Bool) :
    U02CM.fault (faultPath b) 0 = {true} := by
  ext ω
  cases ω <;> simp [U02CM.fault, U02CM.faultAt, faultPath]

theorem fault_faultPath_ne (b : Bool) {i : ℕ} (hi : i ≠ 0) :
    U02CM.fault (faultPath b) i = ∅ := by
  ext ω
  cases ω <;> simp [U02CM.fault, U02CM.faultAt, faultPath, Ne.symm hi]

theorem exceptional_faultPath (b : Bool) :
    U02CM.exceptional 1024 (U02CM.fault (faultPath b)) = {true} := by
  ext ω
  simp only [U02CM.exceptional, Set.mem_iUnion, Finset.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨i, _, hi⟩
    cases ω with
    | false => simp [U02CM.fault, U02CM.faultAt, faultPath] at hi
    | true => rfl
  · rintro rfl
    exact ⟨0, by norm_num, by simp [U02CM.fault, U02CM.faultAt, faultPath]⟩

/-- `Chernoff` holds for `faultMeasure` and `faultPath` even though the fault
event has strictly positive probability. -/
theorem chernoff_faultPath (b : Bool) :
    U02CM.Chernoff faultMeasure 1024 (U02CM.fault (faultPath b)) := by
  intro i _
  by_cases hi : i = 0
  · subst hi
    rw [fault_faultPath_zero, faultMeasure_true]
    exact faultProb_le_exp
  · rw [fault_faultPath_ne b hi, measureReal_empty]
    exact (Real.exp_pos _).le

theorem faultPath_pos_mass (b : Bool) :
    0 < faultMeasure.real (U02CM.fault (faultPath b) 0) := by
  rw [fault_faultPath_zero, faultMeasure_true]
  exact faultProb_pos

/-- Consistency of `U02CM.exception_mass` with a strictly positive fault mass. -/
theorem exception_mass_consistent (b : Bool) :
    0 < faultMeasure.real (U02CM.exceptional 1024 (U02CM.fault (faultPath b))) ∧
    faultMeasure.real (U02CM.exceptional 1024 (U02CM.fault (faultPath b))) * (1024 : ℝ) ^ 4 ≤ 1 := by
  refine ⟨?_, U02CM.exception_mass (by norm_num) (chernoff_faultPath b)⟩
  rw [exceptional_faultPath, faultMeasure_true]
  exact faultProb_pos

/-- `U02CM.theorem1` holds under the non-degenerate fault measure `faultMeasure`. -/
theorem theorem1_fault_content :
    0 < faultMeasure.real (U02CM.fault (faultPath false) 0) ∧
    U02CM.Chernoff faultMeasure 1024 (U02CM.fault (faultPath false)) ∧
    U02CM.Chernoff faultMeasure 1024 (U02CM.fault (faultPath true)) ∧
    U02CM.alternate faultMeasure faultMeasure
      (fun ω => U02CM.time (U02CM.samplePrices 1) false (faultPath false ω))
      (fun ω => U02CM.time (U02CM.samplePrices 1) false (faultPath true ω)) ≤
      48 * (U02CM.overhead 1024 1024 0 0 *
        min (U02CM.target f2 false false) (U02CM.target f2 true false)) := by
  have hr : U02CM.Radix (U02CM.samplePrices 1) 1024 1024 0 0 := by
    norm_num [U02CM.Radix, U02CM.U0, U02CM.samplePrices, U02CM.Meter.time]
  have hw : U02CM.WalkIterate (U02CM.samplePrices 1) := le_rfl
  have hg : U02CM.Grover (U02CM.samplePrices 1) 1024 1024 0 0 := by
    norm_num [U02CM.Grover, U02CM.U0, U02CM.samplePrices, U02CM.Meter.time]
  exact ⟨faultPath_pos_mass false, chernoff_faultPath false, chernoff_faultPath true,
    (U02CM.theorem1 faultMeasure faultMeasure (faultPath false) (faultPath true)
      false (by norm_num) (by simp) hr hw hg (chernoff_faultPath false) (chernoff_faultPath true)).2.2⟩

/-! ### Part 4: Failing cases -/

theorem classes_f1_compl :
    CollList.classes (Finset.univ \ ({0, 1} : Finset (Fin 512))) f1 = ∅ := by
  ext u
  simp only [Targets.mem_classes_iff, Finset.notMem_empty, iff_false, not_and, not_le]
  intro _
  have hsub : CollList.cls (Finset.univ \ ({0, 1} : Finset (Fin 512))) f1 u ⊆ {u} := by
    rw [Finset.subset_iff]
    intro x hx
    simp only [CollList.cls, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton, not_or] at hx
    have hfx : f1 x = x := by unfold f1; rw [ite_eq_right hx.1.2]
    rw [Finset.mem_singleton, ← hfx]
    exact hx.2
  exact (Finset.card_le_card hsub).trans_lt (by rw [Finset.card_singleton]; omega)

/-- Failing case (i): probing `univ \ {0, 1}` on `f1` with `attempts 0 = 1`
violates `History.progress` because no colliding class remains. -/
theorem failing_progress_empty :
    ¬ ∃ H : U02CM.History f1 false,
      H.attempts 0 = 1 ∧
      (H.probes 0 0).domain = Finset.univ \ ({0, 1} : Finset (Fin 512)) ∧
      H.last = 0 := by
  rintro ⟨H, hatt, hdom, hlast⟩
  have hprog := H.progress 0 (by omega) 0 (by simp [hatt])
  simp only [hdom, classes_f1_compl, Finset.card_empty] at hprog
  omega

/-- Failing case (ii): `History.shrink` cannot hold when `resets i = 1`
and `deleted i = 0` at any active stage `i ≤ last`. -/
theorem failing_shrink_zero_deleted {N M : ℕ} {f : Fin N → Fin M} {b : Bool} :
    ¬ ∃ H : U02CM.History f b, ∃ i ≤ H.last, H.resets i = 1 ∧ H.deleted i = 0 := by
  rintro ⟨H, i, hi, hres, hdel⟩
  have hlive : (2 : ℝ) ^ i < U02CM.cutoff N b :=
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hi).trans_lt H.live
  have hr : (2 : ℝ) ≤ U02CM.radius N b ((2 : ℝ) ^ i) :=
    (radius_bounds H.large hlive).1
  have hsh := H.shrink i hi
  rw [hres, hdel] at hsh
  simp only [Nat.cast_one, one_mul, Nat.cast_zero] at hsh
  linarith

theorem failing_shrink_f1 (b : Bool) :
    ¬ ∃ H : U02CM.History f1 b, H.resets 0 = 1 ∧ H.deleted 0 = 0 := by
  rintro ⟨H, hres, hdel⟩
  exact failing_shrink_zero_deleted ⟨H, 0, Nat.zero_le _, hres, hdel⟩

/-- Failing case (iii): `f1` does not satisfy `U02C2.Promised 0 f1`. -/
theorem failing_promised_zero : ¬ U02C2.Promised 0 f1 := by
  intro h
  have hle := h.2
  rw [Z_f1] at hle
  omega

end U02C3
