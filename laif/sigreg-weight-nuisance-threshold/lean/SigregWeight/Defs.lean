import Mathlib

/-!
# The loss of LeJEPA with several views, finite data

`n` equally likely scenes, a batch of `N` distinct scenes, `V` views of each, the first `G` of them global.
Every view of every scene of a batch has its own nuisance, drawn independently from the law `ν`. The encoder is one map
per view type, `h true` for global and `h false` for local views; `h b i u` is the embedding of scene `i` with
nuisance `u`. The loss is the expectation, over the batch and the nuisance, of the invariance term plus `lam` times a
penalty of the `N * V` embeddings.
-/

open MeasureTheory Finset

namespace SigregWeight

/-- The embedding space. -/
abbrev E (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- The type of view `v`: `true` (global) for the first `G` views, `false` (local) for the others. -/
def ty (G : ℕ) {V : ℕ} (v : Fin V) : Bool := decide (v.val < G)

/-- The embeddings of a batch: view `m.2` of the scene `σ m.1` in position `m.1` with its own nuisance `u m`. -/
def views {𝓤 : Type*} (G : ℕ) {N n V d : ℕ} (h : Bool → Fin n → 𝓤 → E d) (σ : Fin N ↪ Fin n)
    (u : Fin N × Fin V → 𝓤) : Fin N × Fin V → E d :=
  fun m => h (ty G m.2) (σ m.1) (u m)

/-- The mean of the global views of one scene. -/
noncomputable def center (G : ℕ) {V d : ℕ} (x : Fin V → E d) : E d :=
  (G : ℝ)⁻¹ • ∑ v with v.val < G, x v

/-- The invariance term: the mean over scenes, views and coordinates of `(h_v - c)²`. -/
noncomputable def inv (G : ℕ) {N V d : ℕ} (z : Fin N × Fin V → E d) : ℝ :=
  (∑ m, ‖z m - center G (fun v => z (m.1, v))‖ ^ 2) / (N * V * d)

/-- The characteristic function of the standard normal law at `t`. -/
noncomputable def gauss (t : ℝ) : ℝ := Real.exp (-t ^ 2 / 2)

/-- The normality test of the points `z m`, `m : M`, with nodes `t`, weights `w` and directions of law `ϑ`:
the mean over `θ` of `|M| Σ_j w_j | |M|⁻¹ Σ_m exp (i t_j θ·z_m) - exp (-t_j²/2) |²`. -/
noncomputable def test {ι : Type*} [Fintype ι] {d : ℕ} (ϑ : Measure (E d)) (t w : ι → ℝ) {M : Type*} [Fintype M]
    (z : M → E d) : ℝ :=
  ∫ θ, (Fintype.card M : ℝ) * ∑ j, w j *
    ‖(((Fintype.card M : ℝ)⁻¹ : ℝ) : ℂ) * ∑ m, Complex.exp (((t j * inner ℝ θ (z m) : ℝ) : ℂ) * Complex.I)
      - ((gauss (t j) : ℝ) : ℂ)‖ ^ 2 ∂ϑ

/-- One test per view: the mean over the views of a function `F` of the `N` embeddings of one view. -/
noncomputable def perView {N V d : ℕ} (F : (Fin N → E d) → ℝ) (z : Fin N × Fin V → E d) : ℝ :=
  (∑ v, F fun k => z (k, v)) / V

/-- The expected loss with penalty `pen`: the mean over the ordered batches of `N` distinct scenes and over
independent nuisances of law `ν`. -/
noncomputable def loss {𝓤 : Type*} [MeasurableSpace 𝓤] (ν : Measure 𝓤) (G : ℕ) {N n V d : ℕ} (lam : ℝ)
    (pen : (Fin N × Fin V → E d) → ℝ) (h : Bool → Fin n → 𝓤 → E d) : ℝ :=
  (∑ σ : Fin N ↪ Fin n, ∫ u, (inv G (views G h σ u) + lam * pen (views G h σ u)) ∂(Measure.pi fun _ => ν))
    / Fintype.card (Fin N ↪ Fin n)

/-- Measurable encoders with finite second moments. -/
structure Admissible {𝓤 : Type*} [MeasurableSpace 𝓤] (ν : Measure 𝓤) {n d : ℕ} (h : Bool → Fin n → 𝓤 → E d) :
    Prop where
  meas : ∀ b i, Measurable (h b i)
  sq : ∀ b i, MemLp (h b i) 2 ν

/-- An encoder is invariant if almost surely all views of a scene have the same embedding. -/
def Invariant {𝓤 : Type*} [MeasurableSpace 𝓤] (ν : Measure 𝓤) (G V : ℕ) {n d : ℕ} (h : Bool → Fin n → 𝓤 → E d) :
    Prop :=
  ∀ i, ∀ᵐ u ∂(Measure.pi fun _ : Fin V => ν), ∀ v v' : Fin V, h (ty G v) i (u v) = h (ty G v') i (u v')

/-- A law of directions with `E (θ·y)² = |y|²/d`, for example the uniform law on the unit sphere. -/
structure IsDirectionLaw {d : ℕ} (ϑ : Measure (E d)) : Prop where
  prob : IsProbabilityMeasure ϑ
  sq : ∀ y, ∫ θ, (inner ℝ θ y) ^ 2 ∂ϑ = ‖y‖ ^ 2 / d

/-- The constant `C = Σ_j w_j t_j²`. -/
noncomputable def curv {ι : Type*} [Fintype ι] (t w : ι → ℝ) : ℝ := ∑ j, w j * t j ^ 2

end SigregWeight
