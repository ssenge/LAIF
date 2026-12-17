import U02CM_Classes

/-!
A stage has one test and initial setup for A, or a filter and a fresh setup
for each search for B. Successful searches are indexed backwards on each
path. The extra search at full precision is charged even on an early stop.
-/
noncomputable section
namespace U02CM
open Finset Real CollList CollListMain U02T1

variable {N M : ℕ} {f : Fin N → Fin M}

structure Probe (N : ℕ) where
  domain : Finset (Fin N)
  s : ℕ
  two : 2 ≤ s
  fits : s ≤ domain.card

def hit (f : Fin N → Fin M) (r : ℝ) (q : Probe N) : ℝ :=
  √r * trials (1 / √(markedFrac f q.domain q.s))

theorem hit_bound {r : ℝ} (q : Probe N) (hr : 0 < r) (hs : r/2 ≤ q.s)
    {i : ℕ} (hi : i + 1 ≤ (classes q.domain f).card) :
    hit f r q ≤ 64 * findRate N r ((i : ℝ) + 1) := by
  have hn : (q.domain.card : ℝ) ≤ N := by
    exact_mod_cast (show q.domain.card ≤ N by simpa using card_le_univ q.domain)
  have hd : (0 : ℝ) < q.domain.card := by
    exact_mod_cast (show 0 < q.domain.card from lt_of_lt_of_le (by have := q.two; omega) q.fits)
  have hn0 := hd.trans_le hn
  have hq : r^2 / (8 * (N : ℝ)^2) ≤ pairProb q.domain.card q.s := by
    calc
      _ = (r/2)^2 / (2 * (N : ℝ)^2) := by field_simp <;> ring
      _ ≤ (q.s : ℝ)^2 / (2 * (q.domain.card : ℝ)^2) := by gcongr
      _ ≤ _ := pairProb_ge q.two q.fits
  have hl : (i : ℝ) + 1 ≤ (classes q.domain f).card := by exact_mod_cast hi
  have he : min 1 (((i : ℝ)+1) * (r^2 / (8 * (N : ℝ)^2))) / 2 ≤
      markedFrac f q.domain q.s := by
    refine le_trans ?_ (lemma2 (f := f) q.two q.fits (by omega))
    exact div_le_div_of_nonneg_right (min_le_min le_rfl
      (mul_le_mul hl hq (by positivity) (by positivity))) (by norm_num)
  have h := (find_rate_bound hn0 hr (by positivity : 0 < (i : ℝ) + 1) he).2
  unfold hit
  have ht := mul_le_mul_of_nonneg_left
    (trials_le (by positivity : 0 ≤ 1 / √(markedFrac f q.domain q.s))) (sqrt_nonneg r)
  calc
    _ ≤ _ := ht
    _ = 16 * (√r / √(markedFrac f q.domain q.s)) := by ring
    _ ≤ _ := by linarith only [h]

def radius (N : ℕ) (b : Bool) (g : ℝ) : ℝ :=
  if b then Targets.rB N g else rg N g

def cutoff (N : ℕ) (b : Bool) : ℝ :=
  if b then √(N : ℝ) else (N : ℝ) ^ ((2 : ℝ)/3)

/-- Doubling after the preceding stage requires distinct output classes
or a failed test above the lower threshold. -/
def Advance (f : Fin N → Fin M) (b : Bool) (i : ℕ) : Prop :=
  (∃ F ⊆ classes univ f, 2 * (2 : ℝ)^i ≤ F.card) ∨
    (b = false ∧ ∃ (D : Finset (Fin N)) (r : ℕ),
      (N : ℝ)/2 ≤ D.card ∧ (r : ℝ) = rg N ((2 : ℝ)^i) ∧
      1/1500 < markedFrac f D r)

theorem advance_A {i : ℕ} (hn : (12 : ℝ) ≤ N)
    (hi : (2 : ℝ)^i < cutoff N false) (ha : Advance f false i) :
    (2 : ℝ)^(i+1) ≤ 96000 * pairs f := by
  rw [pow_succ, mul_comm]
  apply next_guess_bound (show 0 ≤ pairs f from pairCount_nonneg _ _)
  rcases ha with ⟨F, hF, h⟩ | ⟨_, D, r, hd, he, ht⟩
  · right
    have hc : (F.card : ℝ) ≤ (classes univ f).card := by exact_mod_cast card_le_card hF
    exact h.trans (hc.trans (Targets.classes_card_le_pairCount univ f))
  · left
    exact failed_test_bound hn (one_le_pow₀ (by norm_num)) hi hd he
      (pairCount_mono (subset_univ D) f) (by norm_num) ht

theorem advance_B {i : ℕ} (ha : Advance f true i) : (2 : ℝ)^(i+1) ≤ count f := by
  rcases ha with ⟨F, hF, h⟩ | ⟨he, _⟩
  · rw [pow_succ, mul_comm]
    exact h.trans (by unfold count; exact_mod_cast card_le_card hF)
  · contradiction

/-- A trace of the stage counters up to the last walk. Each earlier
search has at least one class for itself and one for every later find.
A failed test has zero finds. Each restart consumes half a subset. -/
structure History (f : Fin N → Fin M) (b : Bool) where
  large : 512 ≤ N
  last : ℕ
  live : (2 : ℝ)^last < cutoff N b
  advance : ∀ i < last, Advance f b i
  attempts : ℕ → ℕ
  probes : ℕ → ℕ → Probe N
  progress : ∀ i ≤ last, ∀ j < min (attempts i) (2 * 2^i),
    (if j = 0 then 0 else (classes (probes i (j-1)).domain f).card) <
      (classes (probes i j).domain f).card
  sizeRange : ∀ i ≤ last, ∀ j < min (attempts i) (2 * 2^i),
    radius N b ((2 : ℝ)^i) / 2 ≤ (probes i j).s ∧
    ((probes i j).s : ℝ) ≤ radius N b ((2 : ℝ)^i)
  resets : ℕ → ℕ
  deleted : ℕ → ℕ
  shrink : ∀ i ≤ last, (resets i : ℝ) * (radius N b ((2 : ℝ)^i) / 2) ≤ deleted i
  distinct : ∑ i ∈ range (last+1), (deleted i : ℝ) ≤ mass f
  scan : Bool
  stop : scan = true → (N : ℝ)/2 < mass f ∨
    (cutoff N b ≤ (2 : ℝ)^(last+1) ∧ Advance f b last)

variable {b : Bool}

theorem History.remaining (H : History f b) (i : ℕ) (hi : i ≤ H.last)
    (j : ℕ) (hj : j < min (H.attempts i) (2 * 2^i)) :
    j + 1 ≤ (classes (H.probes i j).domain f).card := by
  induction j with
  | zero => simpa using H.progress i hi 0 hj
  | succ j ih =>
    have h := H.progress i hi (j+1) hj
    rw [if_neg (by omega : j + 1 ≠ 0), Nat.add_sub_cancel] at h
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih (by omega)) h)

def stage (H : History f b) (i : ℕ) : ℝ :=
  let g := (2 : ℝ)^i
  let r := radius N b g
  let k := min (H.attempts i) (2 * 2^i)
  (if b then ((k : ℝ) + 1) * r else r) +
    √r * trials (4 * (N : ℝ) / r) + ∑ j ∈ range k, hit f r (H.probes i j)

theorem stage_le (H : History f b) {i : ℕ} (hi : i ≤ H.last)
    (hr : 0 < radius N b ((2 : ℝ)^i)) :
    stage H i ≤ 64 * ((if b then 3 * (2 : ℝ)^i * radius N b ((2 : ℝ)^i)
      else radius N b ((2 : ℝ)^i)) + N / √(radius N b ((2 : ℝ)^i)) +
      ∑ j ∈ range (min (H.attempts i) (2 * 2^i)),
        findRate N (radius N b ((2 : ℝ)^i)) ((j : ℝ)+1)) := by
  let r := radius N b ((2 : ℝ)^i)
  let k := min (H.attempts i) (2 * 2^i)
  have hr' : 0 < r := hr
  have hk : (k : ℝ) ≤ 2 * (2 : ℝ)^i := by
    exact_mod_cast (show k ≤ 2 * 2^i from min_le_right _ _)
  have hg : (1 : ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
  have hs : (if b then ((k : ℝ)+1)*r else r) ≤
      64 * (if b then 3 * (2 : ℝ)^i * r else r) := by
    split_ifs
    · nlinarith only [mul_le_mul_of_nonneg_right hk hr'.le,
        mul_le_mul_of_nonneg_right hg hr'.le, hr']
    · linarith
  have he : √r * trials (4 * (N : ℝ) / r) ≤ 64 * (N / √r) := by
    calc
      _ ≤ √r * (16 * (4 * (N : ℝ) / r)) :=
        mul_le_mul_of_nonneg_left (trials_le (by positivity)) (sqrt_nonneg _)
      _ = _ := by
        have hsq := Real.sq_sqrt hr'.le
        field_simp <;> nlinarith only [congrArg (fun x : ℝ => x * (N : ℝ)) hsq, hsq]
  have hw : ∑ j ∈ range k, hit f r (H.probes i j) ≤
      ∑ j ∈ range k, 64 * findRate N r ((j : ℝ)+1) :=
    sum_le_sum fun j hj => hit_bound _ hr' (H.sizeRange i hi j (mem_range.mp hj)).1
      (H.remaining i hi j (mem_range.mp hj))
  rw [← mul_sum] at hw
  simp only [stage]
  rw [mul_add 64, mul_add 64]
  exact add_le_add (add_le_add hs he) hw

theorem stage_B (H : History f true) {i : ℕ} (hi : i ≤ H.last)
    (hn : (12 : ℝ) ≤ N) (hgi : (2 : ℝ)^i ≤ N) :
    stage H i ≤ 320 * Targets.stageExprB N ((2 : ℝ)^i) := by
  let g := (2 : ℝ)^i
  let r := Targets.rB N g
  have hg : 1 ≤ g := one_le_pow₀ (by norm_num)
  have hg0 : 0 < g := by linarith
  have hr : 0 < r := lt_of_lt_of_le (by norm_num) (Targets.rB_bounds hn hg hgi).1
  have hk : ((min (H.attempts i) (2 * 2^i) : ℕ) : ℝ) ≤ 2 * g := by
    unfold g
    exact_mod_cast (min_le_right (H.attempts i) (2 * 2^i))
  have hs := find_sum (Nat.cast_nonneg N) hg hr hk
  have he : (N : ℝ) / √r ≤ N * √(g/r) := by
    rw [Real.sqrt_div hg0.le, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg N)
      (Real.le_sqrt_of_sq_le (by linarith))) (by positivity)
  refine (stage_le H hi hr).trans ?_
  simp only [radius, if_true, Targets.stageExprB]
  change 64 * (3 * g * r + N / √r +
    ∑ j ∈ range (min (H.attempts i) (2 * 2^i)), findRate N r ((j : ℝ)+1)) ≤
      320 * (g*r + g*√r + N*√(g/r))
  linarith only [hs, he, show 0 ≤ g*r by positivity, show 0 ≤ g*√r by positivity]

theorem stages_B (H : History f true) (p : Bool) :
    ∑ i ∈ range (H.last+1), stage H i ≤ 320000 * target f true p := by
  have hn : (12 : ℝ) ≤ N := by exact_mod_cast (by have := H.large; omega : 12 ≤ N)
  have hl : 0 ≤ count f := Nat.cast_nonneg _
  have hI : (2 : ℝ)^H.last ≤ 4 * (count f + 1) := by
    cases he : H.last with
    | zero => rw [pow_zero]; linarith
    | succ i => linarith [advance_B (H.advance i (by omega))]
  have hiN : (2 : ℝ)^H.last ≤ N := by
    have h : (2 : ℝ)^H.last < √(N : ℝ) := H.live
    exact h.le.trans (Real.sqrt_le_iff.mpr ⟨by positivity, by nlinarith⟩)
  have hs := Targets.stagesB_sum hn hl H.last hI hiN
  calc
    _ ≤ ∑ i ∈ range (H.last+1), 320 * Targets.stageExprB N ((2 : ℝ)^i) :=
        sum_le_sum fun i hi => stage_B H (Nat.le_of_lt_succ (mem_range.mp hi)) hn
          ((pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hi))).trans hiN)
    _ ≤ _ := by
      rw [← mul_sum]
      rw [add_comm (count f) 1] at hs
      change _ ≤ 320000 * BB N (count f) (roots f p)
      unfold BB
      linarith only [hs, show 0 ≤ √(N : ℝ) * roots f p from
        mul_nonneg (sqrt_nonneg _) (roots_nonneg f p)]

theorem soften {n k : ℝ} (hn : 1 ≤ n) (hk : 0 ≤ k) :
    n ^ ((2 : ℝ)/3) * (k+1) ^ ((1 : ℝ)/3) + √n * (k+1) ^ ((3 : ℝ)/4) ≤
    3 * BA n k 0 := by
  have hn0 : 0 < n := by linarith
  have ha := Real.one_le_rpow (by linarith : 1 ≤ 1+k) (by norm_num : (0 : ℝ) ≤ 1/3)
  have ha' := le_mul_of_one_le_right
    (by positivity : 0 ≤ n ^ ((2 : ℝ)/3)) ha
  have hb : √n ≤ n ^ ((2 : ℝ)/3) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num)
  rw [add_comm k 1]
  unfold BA
  by_cases h : k ≤ 1
  · have hs : (1+k) ^ ((3 : ℝ)/4) ≤ 2 :=
      (Real.rpow_le_self_of_one_le (by linarith) (by norm_num)).trans (by linarith)
    linarith only [ha', hb, mul_le_mul_of_nonneg_left hs (sqrt_nonneg n),
      show 0 ≤ √n * k ^ ((3 : ℝ)/4) by positivity]
  · have hs := guess_scale (by positivity : 0 ≤ 1+k) hk (by norm_num : (1 : ℝ) ≤ 2)
      (by linarith) (by norm_num : (0 : ℝ) ≤ 3/4) (by norm_num)
    linarith only [ha', mul_le_mul_of_nonneg_left hs (sqrt_nonneg n),
      show 0 ≤ √n * k ^ ((3 : ℝ)/4) by positivity, show 0 ≤ n ^ ((2 : ℝ)/3) by positivity]

theorem stages_A (H : History f false) (p : Bool) :
    ∑ i ∈ range (H.last+1), stage H i ≤ 6000000000 * target f false p := by
  have hn : (12 : ℝ) ≤ N := by exact_mod_cast (by have := H.large; omega : 12 ≤ N)
  have hk : 0 ≤ pairs f := pairCount_nonneg _ _
  have hI : (2 : ℝ)^H.last ≤ 96000 * (pairs f + 1) := by
    cases he : H.last with
    | zero => rw [pow_zero]; linarith
    | succ i =>
      have hi : (2 : ℝ)^i < cutoff N false :=
        (pow_le_pow_right₀ (by norm_num) (by omega : i ≤ H.last)).trans_lt H.live
      linarith [advance_A hn hi (H.advance i (by omega))]
  have hs := listing_sum_scaled N (pairs f) 320 96000 hn hk (by norm_num) (by norm_num)
    H.last H.live hI (stage H) (by
      intro i hi
      have hg : (1 : ℝ) ≤ 2^i := one_le_pow₀ (by norm_num)
      have hi' : (2 : ℝ)^i < (N : ℝ)^((2 : ℝ)/3) :=
        (pow_le_pow_right₀ (by norm_num) hi).trans_lt H.live
      have hr : 0 < rg N ((2 : ℝ)^i) := lt_of_lt_of_le (by norm_num) (rg_bounds hn hg hi').1
      have hk' : ((min (H.attempts i) (2 * 2^i) : ℕ) : ℝ) ≤ 2 * (2 : ℝ)^i := by
        exact_mod_cast min_le_right (H.attempts i) (2 * 2^i)
      refine (stage_le H hi hr).trans ?_
      simp only [radius, Bool.false_eq_true, if_false]
      linarith only [walk_stage_cost hn hg hi' hk'])
  have ht := soften (by linarith : (1 : ℝ) ≤ N) hk
  change _ ≤ 6000000000 * BA N (pairs f) (roots f p)
  unfold BA at ht ⊢
  linarith only [hs, ht, show 0 ≤ (N : ℝ)^((2 : ℝ)/3) * (1+pairs f)^((1 : ℝ)/3) by positivity,
    show 0 ≤ √(N : ℝ) * pairs f ^ ((3 : ℝ)/4) by positivity,
    mul_nonneg (sqrt_nonneg (N : ℝ)) (roots_nonneg f p)]

end U02CM
