import U05Z_Average
import U05CM_Content

/-!
Lean: cost model with named primitive costs.

The bounded attempts use [1, Algorithm 1, Theorem 1] and the order
distribution of [1, Theorem 4]. Steps 1 and 2 use the small-degree
attempt and its check, polynomial arithmetic, squarefree and equal-degree
factorization, order finding, splitting and power sequences. The order
factorization charge is the trial division bound of the recursion.
-/

namespace U05Z
open U05CM U05C2 Filter Topology

/-- The expected budget on each input outside the order tail is
quasilinear. The same bound holds for the mean charge of the bounded
attempts. The full mean includes the exact weighted worst-case charge. -/
def Retained (γ : ℝ) (P : Prims) (A : Small) (o : ShapeOrders)
    (C : AttemptCost) (r : ℕ) : Prop :=
  ∃ (ε η : ℕ → ℝ) (D E : ℕ), Tendsto ε atTop (𝓝 0) ∧ Tendsto η atTop (𝓝 0) ∧
    (∀ n q : ℕ, 2 ≤ n → IsPrimePow q →
      let L := fieldLog q
      let W := worst γ P A n L
      let B := (n : ℝ) ^ (1 + η n) * L ^ E
      W ≤ (n : ℝ) ^ (1 + γ / (1 + γ) + ε n) * L ^ D ∧
      (∀ M (R : Trace n (tpar γ n) M), slowCost P A R L ≤ W) ∧
      meanCost o n q (fun M => inputCost P C r n M L W) =
        meanCost o n q (fun M => attempts P C r n M L) + fallbackProb o n q * W ∧
      meanCost o n q (fun M => attempts P C r n M L) ≤ B ∧
      ∀ x : Fin n → Fin q, x ∉ largeOrders o n q → inputCost P C r n (o n q x) L W ≤ B) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q →
      let L := fieldLog q
      let W := worst γ P A n L
      (((Finset.univ.filter fun x : Fin n → Fin q =>
        (n : ℝ) ^ (1 + η n) * L ^ E < inputCost P C r n (o n q x) L W).card : ℕ) : ℝ) /
          (q : ℝ) ^ n ≤ δ

/-- Theorem 1(c). For every fixed number r of retries on random failure,
the expected exponent is one outside a uniformly vanishing fraction
of inputs. Only the order test contributes to the fallback probability. -/
theorem theorem1c {γ s : ℝ} (hγ : 0 ≤ γ) (hhalf : γ ≤ 1 / 2)
    (P : Prims) (hc : ReductionCosts P) (A : Small) (hs : 0 < s) (ha : CheckedTrials γ s A)
    (o : ShapeOrders) (ho : RareOrders o) (C : AttemptCost) (hC : AverageCase C) (r : ℕ) :
    Retained γ P A o C r := by
  obtain ⟨ε, _, D, _, hε, _, hb⟩ := (theorem1d hγ hhalf P hc A hs ha).2
  have hc' : Bnd 1 (fun n L => C n (precision n) L) := hC
  obtain ⟨E, η, _, hη, hfast⟩ := exists_eps_of_bnd
    (Bnd.const_mul ((r + 1 : ℕ) : ℝ) (by positivity) hc')
  have hf (n q : ℕ) (hn : 2 ≤ n) (hq : IsPrimePow q) (M : ℕ) :
      attempts P C r n M (fieldLog q) ≤ (n : ℝ) ^ (1 + η n) * fieldLog q ^ E :=
    (attempts_le hc hC r n M (by omega) (fieldLog_ge hq.pos)).trans
      (hfast n hn _ (fieldLog_ge hq.pos))
  have hg (n q : ℕ) (hn : 2 ≤ n) (hq : IsPrimePow q) (W : ℝ)
      (x : Fin n → Fin q) (hx : x ∉ largeOrders o n q) :
      inputCost P C r n (o n q x) (fieldLog q) W ≤
        (n : ℝ) ^ (1 + η n) * fieldLog q ^ E := by
    have hx' : ¬ 2 ^ precision n < o n q x :=
      fun h => hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    rw [inputCost, if_neg hx', add_zero]
    exact hf n q hn hq _
  refine ⟨ε, η, D, E, hε, hη, ?_, ?_⟩
  · intro n q hn hq
    have hL := fieldLog_ge hq.pos
    have hL0 : 0 ≤ fieldLog q := by linarith
    have hw := worst_bounds (γ := γ) (P := P) (A := A) (n := n) (L := fieldLog q)
      (B := (n : ℝ) ^ (1 + γ / (1 + γ) + ε n) * fieldLog q ^ D)
      (by positivity) (fun M R => (hb n q hn hq M R).1)
    exact ⟨hw.1, hw.2, mean_eq o P C r n q _ _, mean_le hq (hf n q hn hq), hg n q hn hq _⟩
  · intro δ hδ
    filter_upwards [ho δ hδ, eventually_ge_atTop (2 : ℕ)] with n hrare hn
    intro q hq
    let W := worst γ P A n (fieldLog q)
    exact (expensive_fraction (o := o) (n := n) (q := q)
      (f := fun M => inputCost P C r n M (fieldLog q) W)
      (hg n q hn hq W)).trans (hrare q hq)

/-- Linear attempt and verification costs with a one-quarter chance of
passing each check. -/
noncomputable def quarter : Small := { linear with p := 1 / 4 }

/-- The expected checked charge is 16 at degree two. Omitting the
probability lower bound would allow the incorrect upper bound 8. -/
theorem theorem1d_content :
    ReductionCosts P0 ∧ CheckedTrials 0 (1 / 4) quarter ∧
    TrialBound (1 / 4) quarter ∧ TimeBounds 0 P0 quarter ∧
    checked quarter 2 2 2 = 16 ∧ ¬ TrialBound (1 / 2) quarter := by
  have hc : ReductionCosts P0 := U05CM.theorem1_content.1
  have ha : CheckedTrials 0 (1 / 4) quarter :=
    ⟨le_rfl, by norm_num [quarter], by norm_num [quarter], le_rfl, linear_bound.2.2⟩
  have ht := theorem1d (γ := 0) le_rfl (by norm_num) P0 hc quarter (by norm_num : (0 : ℝ) < 1 / 4) ha
  have he : checked quarter 2 2 2 = 16 := by
    rw [(ht.1 2 2 2 (by norm_num) le_rfl le_rfl).2.2.1]
    norm_num [quarter, linear]
  refine ⟨hc, ha, ht.1, ht.2, he, ?_⟩
  intro h
  have hbad := (h 2 2 2 (by norm_num) le_rfl le_rfl).2.2.2
  rw [he] at hbad
  norm_num [quarter, linear] at hbad

/-- Split inputs have order one. With one retry the linear bound holds,
whereas a cubic preliminary cost violates it even on these inputs. -/
theorem theorem1c_content :
    ReductionCosts P0 ∧ CheckedTrials 0 (1 / 4) quarter ∧ RareOrders splitShape ∧
    AverageCase (fun n _ _ => (n : ℝ)) ∧
    Retained 0 P0 quarter splitShape (fun n _ _ => (n : ℝ)) 1 ∧
    ¬ Retained 0 P0 quarter splitShape (fun n _ _ => (n : ℝ) ^ 3) 1 := by
  have hc := theorem1d_content.1
  have ha := theorem1d_content.2.1
  have hcut (n : ℕ) : ¬ 2 ^ precision n < 1 :=
    not_lt.mpr (one_le_pow₀ (by norm_num : 1 ≤ (2 : ℕ)))
  have he (n q : ℕ) : largeOrders splitShape n q = ∅ := by
    simp only [largeOrders, splitShape, hcut n, Finset.filter_false]
  have ho : RareOrders splitShape := by
    intro δ hδ
    apply Eventually.of_forall
    intro n q _
    simpa [fallbackProb, he] using hδ.le
  have hC : AverageCase (fun n _ _ => (n : ℝ)) := Bnd.nat
  refine ⟨hc, ha, ho, hC, theorem1c le_rfl (by norm_num) P0 hc quarter
    (by norm_num : (0 : ℝ) < 1 / 4) ha splitShape ho _ hC 1, ?_⟩
  rintro ⟨_, η, _, E, _, hη, hb, _⟩
  obtain ⟨n, hn, hbad⟩ := cubic_exceeds (L := fieldLog 2)
    (by norm_num : (1 : ℝ) ≤ 5 / 3) hη E
  let x : Fin n → Fin 2 := fun _ => 0
  have hx : x ∉ largeOrders splitShape n 2 := by simp [he]
  have h := (hb n 2 hn Nat.prime_two.isPrimePow).2.2.2.2 x hx
  apply hbad.not_ge
  simp only [inputCost, splitShape, if_neg (hcut n), add_zero, attempts,
    Finset.sum_range_succ _ 1, Finset.sum_range_one] at h
  simpa [P0] using h

end U05Z
