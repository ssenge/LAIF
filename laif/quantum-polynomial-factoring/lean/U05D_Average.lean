import U05D_Checked

/-!
# The preliminary order test in Theorem 1(c)

Lean: cost model with named primitive costs.

The primitives are one bounded order finding attempt with its associated
factorization stages and the conditional expected charge of the balanced
reduction. The input space consists of the q^n free coefficient vectors
of monic polynomials. Randomness of trials is conditional on a fixed input.
The precision is ℓ = ⌈(log₂ n)²⌉.
-/

namespace U05D
open U05C2 U05CM U05Z Filter Topology

abbrev GoodSets := ∀ n q : ℕ, Finset (Fin n → Fin q)
abbrev Probability := ∀ n q : ℕ, (Fin n → Fin q) → ℝ
abbrev Charges := ℕ → ℕ → ℝ → Prop

/-- Order, trial parameters and bit charge at each coefficient vector. -/
structure Stage where
  order : ShapeOrders
  params : ∀ n q : ℕ, (Fin n → Fin q) → Prims
  cost : ∀ n q : ℕ, (Fin n → Fin q) → AttemptCost

noncomputable def outside (G : GoodSets) (n q : ℕ) : ℝ :=
  ((Finset.univ \ G n q).card : ℝ) / (q : ℝ) ^ n

/-- Uniform decay faster than every inverse polynomial. -/
def Negligible (ε : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ᶠ n in atTop, ε n < 1 / (n : ℝ) ^ k

/-- [1, Theorem 1, Algorithm 1, Theorem 4]. Quantitative average case
hypothesis at the squared logarithm precision. Outside a set of density
at most ε(n), the order fits and independent attempts until success
have quasilinear expected cost. The negligible rate is an explicit
hypothesis on the exceptional set. -/
def AverageOn (S : Stage) (G : GoodSets) : Prop :=
  ∃ (ε : ℕ → ℝ) (F : ℕ → ℝ → ℝ), Negligible ε ∧ Bnd 1 F ∧
    ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → outside G n q ≤ ε n ∧
      ∀ x ∈ G n q,
        let p := (S.params n q x).pc1
        let a := S.cost n q x n (precision n) (fieldLog q)
        x ∉ largeOrders S.order n q ∧ 0 < p ∧ p ≤ 1 ∧ 0 ≤ a ∧
          repeatCost p a ≤ F n (fieldLog q)

/-- [1, Theorem 1, Theorem 4]. There are good sets for [1, Algorithm 1]
with negligible complementary density and quasilinear expected cost. -/
def AverageGuarantee (S : Stage) : Prop := ∃ G, AverageOn S G

/-- Probability that all r + 1 independent calls fail at sufficient precision. -/
noncomputable def residual (S : Stage) (r : ℕ) : Probability :=
  fun n q x => (1 - (S.params n q x).pc1) ^ (r + 1)

/-- The residual probability on small orders may be zero. The threshold
n^(-1/3) also allows any stronger bound n^(-1/3 - δ) for δ > 0. -/
def Decay (G : GoodSets) (ρ : Probability) : Prop :=
  ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → ∀ x ∈ G n q,
    0 ≤ ρ n q x ∧ ρ n q x ≤ (n : ℝ) ^ (-(1 / 3 : ℝ))

/-- If the order exceeds 2^ℓ, the full fallback charge is paid.
Otherwise ρ is the probability of invoking the fallback after the retries. -/
noncomputable def combined (S : Stage) (r : ℕ) (ρ : Probability)
    (n q : ℕ) (x : Fin n → Fin q) (w : ℝ) : ℝ :=
  attempts (S.params n q x) (S.cost n q x) r n (S.order n q x) (fieldLog q) +
    if 2 ^ precision n < S.order n q x then w else ρ n q x * w

/-- With fallback only above the cutoff the charge is the order test
charge of Theorem 1(c). -/
theorem cutoff_only (S : Stage) (r n q : ℕ) (x : Fin n → Fin q) (w : ℝ) :
    combined S r (fun _ _ _ => 0) n q x w =
      inputCost (S.params n q x) (S.cost n q x) r n (S.order n q x) (fieldLog q) w := by
  simp [combined, inputCost]

/-- Every capped sum of reached trial charges is bounded by the
uncapped expected cost for the same input. -/
theorem capped_le (P : Prims) (C : AttemptCost) (r n M : ℕ) (L : ℝ)
    (hM : ¬ 2 ^ precision n < M) (hp : 0 < P.pc1) (hp1 : P.pc1 ≤ 1)
    (ha : 0 ≤ C n (precision n) L) :
    attempts P C r n M L ≤ repeatCost P.pc1 (C n (precision n) L) := by
  have h := (geometric_expected hp le_rfl hp1 ha).2.1
  simp only [attempts, ite_eq_right hM]
  exact sum_le_hasSum (Finset.range (r + 1))
    (fun k _ => mul_nonneg (pow_nonneg (sub_nonneg.mpr hp1) k) ha) h

/-- The factor n^(-1/3) cancels the excess of the worst exponent.
One extra power of the field length absorbs the sum of two terms. -/
theorem weighted_le {N L a w p u v : ℝ} {D K : ℕ}
    (hn : 1 ≤ N) (hl : 2 ≤ L) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (ha : a ≤ N ^ (1 + u) * L ^ D) (hw : w ≤ N ^ (4 / 3 + v) * L ^ K)
    (hp : 0 ≤ p) (hr : p ≤ N ^ (-(1 / 3 : ℝ))) :
    a + p * w ≤ N ^ (1 + (u + v)) * L ^ (D + K + 1) := by
  have hn0 : 0 < N := by linarith
  have hl1 : 1 ≤ L := by linarith
  have hl0 : 0 < L := by linarith
  let B := N ^ (1 + (u + v)) * L ^ (D + K)
  have hB : 0 ≤ B := by unfold B; positivity
  have hfast : a ≤ B := ha.trans (mul_le_mul
    (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
    (pow_le_pow_right₀ hl1 (by omega)) (by positivity) (by positivity))
  have hslow : p * w ≤ B := by
    calc
      _ ≤ p * (N ^ (4 / 3 + v) * L ^ K) := mul_le_mul_of_nonneg_left hw hp
      _ ≤ N ^ (-(1 / 3 : ℝ)) * (N ^ (4 / 3 + v) * L ^ K) :=
        mul_le_mul_of_nonneg_right hr (by positivity)
      _ = N ^ (1 + v) * L ^ K := by
        rw [← mul_assoc, ← Real.rpow_add hn0]
        rw [show -(1 / 3 : ℝ) + (4 / 3 + v) = 1 + v by ring]
      _ ≤ B := mul_le_mul (Real.rpow_le_rpow_of_exponent_le hn (by linarith))
        (pow_le_pow_right₀ hl1 (by omega)) (by positivity) (by positivity)
  calc
    _ ≤ B + B := add_le_add hfast hslow
    _ = B * 2 := by ring
    _ ≤ B * L := mul_le_mul_of_nonneg_left hl hB
    _ = _ := by rw [pow_succ, ← mul_assoc]

/-- A uniform worst case bound for all admissible fallback charges. -/
def WorstBound (W : Charges) : Prop :=
  ∃ (v : ℕ → ℝ) (K : ℕ), (∀ n, 0 ≤ v n) ∧ Tendsto v atTop (𝓝 0) ∧
    ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → ∀ w, W n q w →
      w ≤ (n : ℝ) ^ (4 / 3 + v n) * fieldLog q ^ K

/-- A single exponent error and field logarithm power work for every
good input and every admissible fallback. The exceptional fraction is
uniform in the prime power q. -/
def TypicalOn (G : GoodSets) (S : Stage) (r : ℕ) (ρ : Probability) (W : Charges) : Prop :=
  ∃ (η : ℕ → ℝ) (D : ℕ), Tendsto η atTop (𝓝 0) ∧
    (∀ k : ℕ, ∀ᶠ n in atTop, ∀ q : ℕ, IsPrimePow q → outside G n q < 1 / (n : ℝ) ^ k) ∧
    ∀ n q : ℕ, 1 ≤ n → IsPrimePow q → ∀ x ∈ G n q, ∀ w, W n q w →
      combined S r ρ n q x w ≤ (n : ℝ) ^ (1 + η n) * fieldLog q ^ D

def TypicalBound (S : Stage) (r : ℕ) (ρ : Probability) (W : Charges) : Prop :=
  ∃ G, TypicalOn G S r ρ W

/-- The preliminary stage and the probability weighted fallback retain
the same good sets and the same exceptional density bound. -/
theorem combine {S : Stage} {G : GoodSets} {ρ : Probability} {W : Charges} (r : ℕ)
    (hS : AverageOn S G) (hρ : Decay G ρ) (hW : WorstBound W) :
    TypicalOn G S r ρ W := by
  obtain ⟨ε, F, hε, hF, hg⟩ := hS
  obtain ⟨u, D, hu, htu, hf⟩ := U05B.uniform_bound hF
  obtain ⟨v, K, hv, htv, hw⟩ := hW
  refine ⟨fun n => u n + v n, D + K + 1, ?_, ?_, ?_⟩
  · simpa only [add_zero] using htu.add htv
  · intro k
    filter_upwards [hε k, eventually_ge_atTop (1 : ℕ)] with n he hn
    intro q hq
    exact (hg n q hn hq).1.trans_lt he
  intro n q hn hq x hx w hmem
  obtain ⟨hsmall, hp, hp1, ha, hc⟩ := (hg n q hn hq).2 x hx
  have hm : ¬ 2 ^ precision n < S.order n q x :=
    fun h => hsmall (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  have hL := fieldLog_ge hq.pos
  have hcap := capped_le (S.params n q x) (S.cost n q x) r n (S.order n q x)
    (fieldLog q) hm hp hp1 ha
  obtain ⟨h0, hr⟩ := hρ n q hn hq x hx
  rw [combined, ite_eq_right hm]
  exact weighted_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hL (hu n) (hv n)
    (hcap.trans (hc.trans (hf n _ hn hL))) (hw n q hn hq w hmem) h0 hr

end U05D
