import Mathlib
import MlweC
import MlweD
/-! `SphereRescale` (Corollaries 4 and 6, spherical noise from Theorem 5), in a model.

Model.  Instances are drawn from a finite type `Ω`.  A *world* gives, for every parameter set
`P`, the law `DG P` of an instance with Gaussian noise of rate `P.α` and the law `DS P` of an
instance with spherical noise of rate `P.α`.  A solver is a function `s : Ω → ℝ` with values in
`[0,1]` (its success probability on each instance).  `Alg c P F s` abstractly says: there is an
algorithm with factor `F` built from the solver `s`.
* `Red`  : a solver with mean success `≥ 0.89 δ` on `DG P` yields `Alg` (Theorem 5 run with
  the acceptance probability of Lemma 2(a) at the perturbed rates).
* `RedS` : a solver with mean success `≥ 0.9 δ` on `DS P` yields `Alg` (acceptance `0.9 δ`
  of Lemma 2(a)).
Cited, classical: `Pinsker` (total variation at most `sqrt (KL/2)`) and `GaussKL` (divergence of
the two noise laws).  Proved here: the transfer of success probability across total variation
(`transfer_le`), the combination with the parameter arithmetic, `sphereRescale_model`.
Non-vacuity: `world_unit_ok`, `sphereRescale_fails_without_kl`. -/
open Real MlweC

namespace MlweE

variable {Ω : Type} [Fintype Ω]

/-- A probability law on the finite set `Ω`. -/
def IsLaw (p : Ω → ℝ) : Prop := (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1

/-- A solver: a success probability for every instance. -/
def IsSolver (s : Ω → ℝ) : Prop := ∀ ω, 0 ≤ s ω ∧ s ω ≤ 1

/-- Mean success of the solver `s` under the law `p`. -/
def mean (p s : Ω → ℝ) : ℝ := ∑ ω, p ω * s ω

/-- Total variation (statistical) distance. -/
noncomputable def tv (p q : Ω → ℝ) : ℝ := (∑ ω, |p ω - q ω|) / 2

/-- Kullback-Leibler divergence `∑ p log (p/q)`. -/
noncomputable def kl (p q : Ω → ℝ) : ℝ := ∑ ω, p ω * log (p ω / q ω)

/-- The transfer of the mean success across total variation: the loss is at most `tv p q`. -/
lemma transfer_le {p q s : Ω → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hs : IsSolver s) :
    |mean p s - mean q s| ≤ tv p q := by
  have h0 : ∑ ω, (p ω - q ω) = 0 := by rw [Finset.sum_sub_distrib, hp.2, hq.2]; ring
  have e : mean p s - mean q s = ∑ ω, (p ω - q ω) * (s ω - 1 / 2) := by
    have : ∑ ω, (p ω - q ω) * (s ω - 1 / 2)
        = ∑ ω, (p ω * s ω - q ω * s ω) - (1 / 2) * ∑ ω, (p ω - q ω) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun ω _ => by ring
    rw [this, h0, Finset.sum_sub_distrib]; unfold mean; ring
  rw [e]
  unfold tv
  have hb : ∀ ω, |(p ω - q ω) * (s ω - 1 / 2)| ≤ |p ω - q ω| / 2 := by
    intro ω
    rw [abs_mul]
    have := hs ω
    have : |s ω - 1 / 2| ≤ 1 / 2 := abs_le.2 ⟨by linarith [this.1], by linarith [this.2]⟩
    calc |p ω - q ω| * |s ω - 1 / 2| ≤ |p ω - q ω| * (1 / 2) := by gcongr
      _ = _ := by ring
  calc |∑ ω, (p ω - q ω) * (s ω - 1 / 2)| ≤ ∑ ω, |(p ω - q ω) * (s ω - 1 / 2)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ ω, |p ω - q ω| / 2 := Finset.sum_le_sum fun ω _ => hb ω
    _ = _ := by rw [← Finset.sum_div]

/-- **Pinsker's inequality** (classical; Pinsker 1964, Csiszar 1967, Kullback 1967): for laws
`p`, `q` with `q > 0`, `tv p q ≤ sqrt (KL(p‖q)/2)`. -/
def Pinsker (Ω : Type) [Fintype Ω] : Prop :=
  ∀ p q : Ω → ℝ, IsLaw p → IsLaw q → (∀ ω, 0 < q ω) → tv p q ≤ sqrt (kl p q / 2)

/-- A world: the laws of Gaussian-noise and spherical-noise instances, and the number
`Y P = m' N` of coordinates entering the divergence. -/
structure World (Ω : Type) where
  DG : Par → Ω → ℝ
  DS : Par → Ω → ℝ
  Y : Par → ℝ

/-- The world is well formed over every admissible parameter set. -/
def WorldOK (W : World Ω) : Prop :=
  ∀ c P, Cond c P → IsLaw (W.DG (sphPar P)) ∧ IsLaw (W.DS P) ∧ (∀ ω, 0 < W.DS P ω) ∧ 0 < W.Y P

/-- **Divergence of the two noise laws** (classical Gaussian divergence formula, applied to the
offsets of size `ρ`): with `ρ = δ / (50 sqrt Y)` the divergence of the Gaussian-noise law at rate
`α' = α / sph P` from the spherical law at rate `α` is at most `Y x² / 2`, `x = 1 - 1/(1+ρ)`. -/
def GaussKL (W : World Ω) : Prop :=
  ∀ c P, Cond c P →
    kl (W.DG (sphPar P)) (W.DS P) ≤
      W.Y P * (1 - 1 / (1 + P.δ / (50 * sqrt (W.Y P)))) ^ 2 / 2

/-- `Red`: a solver with mean success at least `0.89 δ` on `DG P` yields the algorithm. -/
def Red (W : World Ω) (Alg : ℕ → Par → ℝ → (Ω → ℝ) → Prop) (c : ℕ) (P : Par) (F : ℝ) : Prop :=
  ∀ s, IsSolver s → 0.89 * P.δ ≤ mean (W.DG P) s → Alg c P F s

/-- `RedS`: a solver with mean success at least `0.9 δ` on `DS P` yields the algorithm (run
at the rate `α' = α / sph P`). -/
def RedS (W : World Ω) (Alg : ℕ → Par → ℝ → (Ω → ℝ) → Prop) (c : ℕ) (P : Par) (F : ℝ) : Prop :=
  ∀ s, IsSolver s → 0.9 * P.δ ≤ mean (W.DS P) s → Alg c (sphPar P) F s

/-- Pinsker and the divergence give statistical distance at most `δ/100`. -/
lemma tv_le {W : World Ω} (hW : WorldOK W) (hP : Pinsker Ω) (hK : GaussKL W) {c : ℕ} {P : Par}
    (hc : Cond c P) : tv (W.DG (sphPar P)) (W.DS P) ≤ P.δ / 100 := by
  obtain ⟨h1, h2, h3, hY⟩ := hW c P hc
  obtain ⟨-, -, -, -, -, -, -, -, hδ0, -⟩ := hc.2.2
  have hδ : 0 ≤ P.δ := hδ0.le
  refine (hP _ _ h1 h2 h3).trans ?_
  have := hK c P hc
  have h := cor4_sd_le hY hδ (rfl : P.δ / (50 * sqrt (W.Y P)) = P.δ / (50 * sqrt (W.Y P)))
  refine le_trans (Real.sqrt_le_sqrt ?_) h
  linarith

/-- **`SphereRescale`** in the model: Pinsker plus the divergence plus the transfer. -/
theorem sphereRescale_model {W : World Ω} (Alg : ℕ → Par → ℝ → (Ω → ℝ) → Prop)
    (hW : WorldOK W) (hP : Pinsker Ω) (hK : GaussKL W) :
    SphereRescale (Red W Alg) (RedS W Alg) := by
  intro c P F hc hR s hs hE
  obtain ⟨h1, h2, -, -⟩ := hW c P hc
  have hd := tv_le hW hP hK hc
  have ht := transfer_le h2 h1 hs
  have hd' : |mean (W.DS P) s - mean (W.DG (sphPar P)) s| ≤ P.δ / 100 := by
    refine ht.trans ?_
    rw [tv, ← tv]; 
    unfold tv at hd ⊢
    have : ∑ ω, |W.DS P ω - W.DG (sphPar P) ω| = ∑ ω, |W.DG (sphPar P) ω - W.DS P ω| :=
      Finset.sum_congr rfl fun ω _ => abs_sub_comm _ _
    rw [this]; exact hd
  exact hR s hs (accept_transfer hE hd')

/-! ## Non-vacuity -/

/-- Pinsker holds on a one-point space. -/
lemma pinsker_unit : Pinsker Unit := by
  intro p q hp hq _
  have : p = q := by
    funext u; have := hp.2; have := hq.2; simp at *; linarith
  subst this
  simp [tv]
  positivity

/-- The one-point world satisfies all hypotheses. -/
lemma world_unit_ok :
    WorldOK (Ω := Unit) ⟨fun _ _ => 1, fun _ _ => 1, fun _ => 1⟩ ∧
    GaussKL (Ω := Unit) ⟨fun _ _ => 1, fun _ _ => 1, fun _ => 1⟩ := by
  refine ⟨fun c P _ => ⟨⟨fun _ => by norm_num, by simp⟩, ⟨fun _ => by norm_num, by simp⟩,
    fun _ => by norm_num, by norm_num⟩, fun c P _ => ?_⟩
  simp [kl]
  positivity

/-- The conclusion fails without the divergence hypothesis: the Gaussian-noise law is a point
mass and the spherical law puts mass `99/100` on the other instance.  With `Alg` the
success of the solver on the first instance, `Red` holds but `RedS` fails
(the solver that succeeds exactly on the other instance reaches `0.99`), for `exPar 2`.
The world is well formed. -/
lemma sphereRescale_fails_without_kl :
    ∃ W : World Bool, ∃ Alg : ℕ → Par → ℝ → (Bool → ℝ) → Prop,
      WorldOK W ∧ ¬ SphereRescale (Red W Alg) (RedS W Alg) := by
  refine ⟨⟨fun _ ω => if ω then 1 else 0, fun _ ω => if ω then 1 / 100 else 99 / 100,
    fun _ => 1⟩, fun _ P _ s => 0.89 * P.δ ≤ s true, ?_, ?_⟩
  · refine fun c P _ => ⟨⟨fun ω => by cases ω <;> norm_num, ?_⟩,
      ⟨fun ω => by cases ω <;> norm_num, ?_⟩, fun ω => by cases ω <;> norm_num, by norm_num⟩
    · simp [Fintype.sum_bool]
    · simp [Fintype.sum_bool]; norm_num
  · intro h
    have hc := exPar_basic (q := 2) le_rfl
    have key := h 4 (exPar 2) 0 hc
    have hs : IsSolver (fun ω : Bool => if ω then (0 : ℝ) else 1) :=
      fun ω => by cases ω <;> norm_num
    have := key (fun s _ hm => by simpa [mean, Fintype.sum_bool] using hm) _ hs
      (by simp [mean, exPar]; norm_num)
    simp [sphPar, exPar] at this
    norm_num at this

#print axioms sphereRescale_model
#print axioms transfer_le
#print axioms tv_le
#print axioms world_unit_ok
#print axioms sphereRescale_fails_without_kl

end MlweE
