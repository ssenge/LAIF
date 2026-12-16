import Mathlib
import MlweB
import MlweC
import MlweD
import MlweE
import MlweG
/-! Corollary 6 in one model (part 1 of `MlweH`).

Model.  A *solver world* `SWorld` gives, for every conductor `c` and every `k, q, m`, a finite
type `Ωs c k q m` of search instances (secret included) and a finite type `Ωd c k q m` of decision
instances, with the laws of the instances (Gaussian noise `DG`, spherical noise `DS`, real
decision samples `Dreal`, uniform decision samples `Dunif`).  A solver is a success probability on
`Ωs`, a distinguisher an acceptance probability on `Ωd`.  The output predicate `OutW c d ε f`
says that linearly independent vectors within the factor `f` of the smoothing scale `η_ε` are
output for module lattices of conductor `c` and rank `d`.

Cited, classical or from other work: `Pinsker`, `GaussKL`, `Prop22` ([1, Proposition 22.2], one
round), `InitOut` (an output with some finite factor exists: the input basis), `OutMono`
(monotonicity of the smoothing parameter).
Proved here: `SphereRescale` (transfer of success across total variation), `IterCore` (through
`MlweG.iterCore_of_model`), Theorem 5(a), Corollary 6 and `Cor6Spec`. -/
open Real MlweC MlweE

namespace MlweH

structure SWorld where
  Ωs : ℕ → ℕ → ℕ → ℕ → Type
  fs : ∀ c k q m, Fintype (Ωs c k q m)
  Ωd : ℕ → ℕ → ℕ → ℕ → Type
  fd : ∀ c k q m, Fintype (Ωd c k q m)
  DG : ∀ c k q m, ℝ → Ωs c k q m → ℝ
  DS : ∀ c k q m, ℝ → Ωs c k q m → ℝ
  Dreal : ∀ c k q m, ℝ → Ωd c k q m → ℝ
  Dunif : ∀ c k q m, Ωd c k q m → ℝ
  Y : ℕ → Par → ℝ
  OutW : ℕ → ℕ → ℝ → ℝ → Prop
  /-- Admissible solvers: those of the form "success probability of a randomized guess that sees
  only the instance, not the secret". -/
  Adm : ∀ c k q m, (Ωs c k q m → ℝ) → Prop
  /-- Admissible distinguishers: functions of the observable instance. -/
  AdmD : ∀ c k q m, (Ωd c k q m → ℝ) → Prop

attribute [instance] SWorld.fs SWorld.fd

namespace SWorld
variable (W : SWorld)

/-- A `δ`-solver: a success probability with mean at least `δ` on the spherical search instances. -/
def Solv (c k q : ℕ) (α : ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∃ s : W.Ωs c k q m → ℝ, IsSolver s ∧ W.Adm c k q m s ∧ δ ≤ mean (W.DS c k q m α) s

/-- A `δ`-distinguisher: acceptance probabilities differ by at least `δ`. -/
def Dist (c k q : ℕ) (α : ℝ) (m : ℕ) (δ : ℝ) : Prop :=
  ∃ D : W.Ωd c k q m → ℝ, IsSolver D ∧ W.AdmD c k q m D ∧
    δ ≤ |mean (W.Dreal c k q m α) D - mean (W.Dunif c k q m) D|

/-- Reduction from a solver on Gaussian-noise instances (acceptance `0.89 δ`). -/
def Red (Ce : ℝ) (c : ℕ) (P : Par) (F : ℝ) : Prop :=
  ∀ s : W.Ωs c P.k P.q P.m → ℝ, IsSolver s → W.Adm c P.k P.q P.m s → 0.89 * P.δ ≤ mean (W.DG c P.k P.q P.m P.α) s →
    W.OutW c P.d (eps Ce P) F

/-- Reduction from a solver on spherical-noise instances (acceptance `0.9 δ`), run at the rate
`α' = α / sph P`. -/
def RedS (Ce : ℝ) (c : ℕ) (P : Par) (F : ℝ) : Prop :=
  ∀ s : W.Ωs c P.k P.q P.m → ℝ, IsSolver s → W.Adm c P.k P.q P.m s → 0.9 * P.δ ≤ mean (W.DS c P.k P.q P.m P.α) s →
    W.OutW c (sphPar P).d (eps Ce (sphPar P)) F

/-- Well-formedness of the laws. -/
def WorldOK : Prop :=
  ∀ c P, Cond c P → IsLaw (W.DG c P.k P.q P.m (sphPar P).α) ∧ IsLaw (W.DS c P.k P.q P.m P.α) ∧
    (∀ ω, 0 < W.DS c P.k P.q P.m P.α ω) ∧ 0 < W.Y c P

/-- Pinsker's inequality on every instance space (classical). -/
def PinskerAll : Prop := ∀ c k q m, Pinsker (W.Ωs c k q m)

/-- Divergence of the Gaussian-noise law at rate `α/sph` from the spherical law at rate `α`
(classical Gaussian divergence formula). -/
def GaussKL : Prop :=
  ∀ c P, Cond c P →
    kl (W.DG c P.k P.q P.m (sphPar P).α) (W.DS c P.k P.q P.m P.α) ≤
      W.Y c P * (1 - 1 / (1 + P.δ / (50 * sqrt (W.Y c P)))) ^ 2 / 2

/-- [1, Proposition 22.2] (one round of the iteration) in the abstract form of `MlweB`. -/
def Prop22 (Ce : ℝ) : Prop :=
  ∀ c P, Cond c P → ∀ s : W.Ωs c P.k P.q P.m → ℝ, IsSolver s → W.Adm c P.k P.q P.m s →
    0.89 * P.δ ≤ mean (W.DG c P.k P.q P.m P.α) s → ∀ r sw : ℝ, 0 < r → 0 < sw →
      1 / sw ≤ r / sqrt 2 → W.OutW c P.d (eps Ce P) r → W.OutW c P.d (eps Ce P) (1 / sw)

/-- The input basis gives an output with some finite factor. -/
def InitOut : Prop := ∀ c d ε, ∃ r0 : ℝ, 0 < r0 ∧ W.OutW c d ε r0

/-- Monotonicity of the smoothing parameter: a weaker `ε` and a larger factor still hold. -/
def OutMonoW : Prop :=
  ∀ c d (ε₁ ε₂ f₁ f₂ : ℝ), ε₁ ≤ ε₂ → f₁ ≤ f₂ → W.OutW c d ε₂ f₁ → W.OutW c d ε₁ f₂

variable {W}

lemma monoRed (hm : W.OutMonoW) (Ce : ℝ) : MonoRed (W.Red Ce) := by
  intro c P F F' hF hR s hs ha hE
  exact hm c P.d _ _ F F' le_rfl hF (hR s hs ha hE)

lemma monoRedS (hm : W.OutMonoW) (Ce : ℝ) (c : ℕ) (P : Par) {F F' : ℝ} (hF : F ≤ F')
    (hR : W.RedS Ce c P F) : W.RedS Ce c P F' := by
  intro s hs ha hE
  exact hm c _ _ _ F F' le_rfl hF (hR s hs ha hE)

/-- Pinsker and the divergence give statistical distance at most `δ/100`. -/
lemma tv_le' (hW : W.WorldOK) (hP : W.PinskerAll) (hK : W.GaussKL) {c : ℕ} {P : Par}
    (hc : Cond c P) :
    tv (W.DG c P.k P.q P.m (sphPar P).α) (W.DS c P.k P.q P.m P.α) ≤ P.δ / 100 := by
  obtain ⟨h1, h2, h3, hY⟩ := hW c P hc
  obtain ⟨-, -, -, -, -, -, -, -, hδ0, -⟩ := hc.2.2
  have hδ : 0 ≤ P.δ := hδ0.le
  refine (hP c P.k P.q P.m _ _ h1 h2 h3).trans ?_
  have := hK c P hc
  have h := cor4_sd_le hY hδ
    (rfl : P.δ / (50 * sqrt (W.Y c P)) = P.δ / (50 * sqrt (W.Y c P)))
  refine le_trans (Real.sqrt_le_sqrt ?_) h
  linarith

/-- **`SphereRescale`** in the model. -/
theorem sphereRescale_world (Ce : ℝ) (hW : W.WorldOK) (hP : W.PinskerAll) (hK : W.GaussKL) :
    SphereRescale (W.Red Ce) (W.RedS Ce) := by
  intro c P F hc hR s hs ha hE
  obtain ⟨h1, h2, -, -⟩ := hW c P hc
  have hd := tv_le' hW hP hK hc
  have ht := transfer_le h2 h1 hs
  have hd' : |mean (W.DS c P.k P.q P.m P.α) s - mean (W.DG c P.k P.q P.m (sphPar P).α) s| ≤
      P.δ / 100 := by
    refine ht.trans ?_
    unfold tv at hd ⊢
    have : ∑ ω, |W.DS c P.k P.q P.m P.α ω - W.DG c P.k P.q P.m (sphPar P).α ω| =
        ∑ ω, |W.DG c P.k P.q P.m (sphPar P).α ω - W.DS c P.k P.q P.m P.α ω| :=
      Finset.sum_congr rfl fun ω _ => abs_sub_comm _ _
    rw [this]; exact hd
  exact hR s hs ha (accept_transfer hE hd')

/-- `IterCore` in the model (through `MlweG.iterCore_of_model`). -/
theorem iterCore_world {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hm : W.OutMonoW)
    (hI : W.InitOut) (h22 : W.Prop22 Ce) : IterCore (W.Red Ce) C1 Ce := by
  refine MlweG.iterCore_of_model (Good := W.Red Ce) hC1 hCe ?_ ?_ ?_ (fun _ _ _ _ h => h)
  · intro c P hc r sw hr hsw hcon hR s hs ha hE
    exact h22 c P hc s hs ha hE r sw hr hsw hcon (hR s hs ha hE)
  · intro c P r r' _ hrr hR s hs ha hE
    exact hm c P.d _ _ r r' le_rfl hrr (hR s hs ha hE)
  · intro c P _
    obtain ⟨r0, hr0, hO⟩ := hI c P.d (eps Ce P)
    exact ⟨r0, hr0, fun s _ _ _ => hO⟩


/-- The interface of `MlweD` realised in the world. -/
def iface (W : SWorld) : MlweD.MlweInterface where
  Dist := W.Dist
  Solv := W.Solv
  Out := W.OutW

lemma eps_pos {C : ℝ} {P : Par} (h : Basic P) : 0 < eps C P := by
  obtain ⟨-, -, hm, -, hn, -, ha0, ha1, hδ0, -⟩ := h
  unfold eps
  have hL : 0 < log (2 / P.α) := Real.log_pos (by rw [lt_div_iff₀ ha0]; nlinarith)
  have hn' : (0 : ℝ) < P.n := by exact_mod_cast (by omega : 0 < P.n)
  have hm' : (0 : ℝ) < P.m := by exact_mod_cast hm
  positivity

lemma log_inv_eps {C : ℝ} {P : Par} (h : Basic P) : log (1 / eps C P) = C * log (X P) := by
  have := kappaSq_eq (C := C) h
  unfold kappaSq at this
  linarith

lemma eps_le_of_logX {C C' : ℝ} {P P' : Par} (h : Basic P) (h' : Basic P')
    (hl : C' * log (X P') ≤ C * log (X P)) : eps C P ≤ eps C' P' := by
  have h1 : 0 < eps C P := eps_pos h
  have h2 : 0 < eps C' P' := eps_pos h'
  have : log (1 / eps C' P') ≤ log (1 / eps C P) := by
    rw [log_inv_eps h, log_inv_eps h']; exact hl
  rw [Real.log_le_log_iff (by positivity) (by positivity)] at this
  rw [one_div, one_div] at this
  exact (inv_le_inv₀ h2 h1).1 this

lemma sph_eq {P : Par} (hδ : 0 ≤ P.δ) :
    sph P = ((P.m + log (2 / P.δ)) * P.N) ^ ((1 : ℝ) / 4) / sqrt P.δ := by
  unfold sph m1
  have : P.δ ^ (-(1 : ℝ) / 2) = (sqrt P.δ)⁻¹ := by
    rw [Real.sqrt_eq_rpow, show -(1 : ℝ) / 2 = -(1 / 2) by ring, Real.rpow_neg hδ]
  rw [this]; simp [div_eq_mul_inv]


lemma cor6_const_mono {Ce C : ℝ} (hm : W.OutMonoW) (hC0 : 0 < C)
    (h : ∀ c P, Cond c P → C * sqrt P.n * kappa C P * sph P ≤ P.α * P.q →
      W.RedS Ce c P (C * P.n * kappa C P / P.α * sph P)) :
    ∀ C', C ≤ C' → ∀ c P, Cond c P → C' * sqrt P.n * kappa C' P * sph P ≤ P.α * P.q →
      W.RedS Ce c P (C' * P.n * kappa C' P / P.α * sph P) := by
  intro C' hC c P hc hh
  have hb := hc.2.2
  have hN : 1 ≤ P.N := by
    have := two_le_totient hc.1; rw [hc.2.1]; omega
  have hsp := sph_pos hb hN
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hκ1 : kappa C P ≤ kappa C' P := kappa_mono hb hC0.le hC
  have hκ0 := kappa_nonneg C P
  have hn0 : (0 : ℝ) ≤ P.n := by positivity
  have hsn := Real.sqrt_nonneg (P.n : ℝ)
  refine monoRedS hm Ce c P ?_ (h c P hc (le_trans ?_ hh))
  · have : C * (P.n : ℝ) * kappa C P ≤ C' * P.n * kappa C' P := by
      have h1 : C * kappa C P ≤ C' * kappa C' P := by
        nlinarith [mul_le_mul hC hκ1 hκ0 (by linarith : (0:ℝ) ≤ C')]
      nlinarith [mul_le_mul_of_nonneg_left h1 hn0]
    gcongr
  · have : C * kappa C P ≤ C' * kappa C' P := by
      nlinarith [mul_le_mul hC hκ1 hκ0 (by linarith : (0:ℝ) ≤ C')]
    have h2 : C * sqrt (P.n : ℝ) * kappa C P ≤ C' * sqrt (P.n : ℝ) * kappa C' P := by
      nlinarith [mul_le_mul_of_nonneg_left this hsn]
    exact mul_le_mul_of_nonneg_right h2 hsp.le

/-- **`Cor6Spec`** for the interface of the world, from the cited primitives. -/
theorem cor6Spec_world {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hW : W.WorldOK)
    (hP : W.PinskerAll) (hK : W.GaussKL) (hm : W.OutMonoW) (hI : W.InitOut) (h22 : W.Prop22 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec W.iface C₆ := by
  have hIt := iterCore_world hC1 hCe hm hI h22
  have h5 := thm5a_of_core (monoRed hm Ce) hC1 hCe hIt
  have h6 := cor6_of_core (monoRed hm Ce) h5 (sphereRescale_world Ce hW hP hK)
  obtain ⟨C, hC0, hCor⟩ := h6
  have hmono := cor6_const_mono hm hC0 hCor
  refine ⟨max (max C (7 * Ce)) 1, le_max_right _ _, ?_⟩
  set C₆ := max (max C (7 * Ce)) 1 with hC₆
  have hC6C : C ≤ C₆ := (le_max_left _ _).trans (le_max_left _ _)
  have hC67 : 7 * Ce ≤ C₆ := (le_max_right _ _).trans (le_max_left _ _)
  have hC61 : 1 ≤ C₆ := le_max_right _ _
  intro c N d k m q α δ ε κ ℓ hc hN hd hdk hm1 hq hα0 hα1 hδ0 hδ1 hℓ hε hκ hcond hsolv
  obtain ⟨s, hs, hadm, hmean⟩ := hsolv
  have hN2 : 2 ≤ N := hN ▸ two_le_totient hc
  have hlf : 1 ≤ ⌊ℓ⌋₊ := Nat.le_floor (by simpa using hℓ)
  let P : Par := ⟨N, d, k, m, q, ⌊ℓ⌋₊, α, δ⟩
  have hb : Basic P := ⟨hd, hdk, hm1, hq, by show 2 ≤ N * d; nlinarith, hlf, hα0, hα1, hδ0, hδ1⟩
  have hcP : Cond c P := ⟨hc, hN, hb⟩
  have hN1 : 1 ≤ P.N := by show 1 ≤ N; omega
  have hbs : Basic (sphPar P) := sphPar_basic hb hN1
  have hε' : ε = eps C₆ P := hε
  have hκle : kappa C₆ P ≤ κ := by
    rw [hκ]; unfold kappa kappaSq
    apply Real.sqrt_le_sqrt
    rw [hε']
    have hlfpos : (0 : ℝ) < (⌊ℓ⌋₊ : ℝ) := Nat.cast_pos.2 (by omega)
    have : log (P.ℓ : ℝ) ≤ log ℓ := Real.log_le_log hlfpos (Nat.floor_le (by linarith))
    linarith
  have hκ0 := kappa_nonneg C P
  have hκ1 : kappa C P ≤ kappa C₆ P := kappa_mono hb hC0.le hC6C
  have hsp := sph_pos hb hN1
  have hsq : sph P = ((m + log (2 / δ)) * N) ^ ((1 : ℝ) / 4) / sqrt δ := sph_eq hδ0.le
  have hn : (P.n : ℝ) = ((N * d : ℕ) : ℝ) := rfl
  have hsn := Real.sqrt_nonneg (P.n : ℝ)
  have hQ : 0 ≤ ((m + log (2 / δ)) * N : ℝ) ^ ((1 : ℝ) / 4) := Real.rpow_nonneg (by
    have : 0 ≤ log (2 / δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
    positivity) _
  have hcondC : C * sqrt (P.n : ℝ) * kappa C P * sph P ≤ P.α * P.q := by
    refine le_trans ?_ hcond
    rw [hsq, hn]
    have h1 : C * kappa C P ≤ C₆ * κ := by
      nlinarith [mul_le_mul hC6C (hκ1.trans hκle) hκ0 (by linarith : (0:ℝ) ≤ C₆)]
    have h2 : C * sqrt (((N * d : ℕ) : ℝ)) * kappa C P ≤ C₆ * sqrt (((N * d : ℕ) : ℝ)) * κ := by
      have := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg (((N * d : ℕ) : ℝ)))
      nlinarith
    rw [← mul_div_assoc]
    gcongr
  have hR := hmono C₆ hC6C c P hcP (by
    refine le_trans ?_ hcond
    rw [hsq, hn]
    rw [← mul_div_assoc]
    gcongr)
  have hF : C₆ * (P.n : ℝ) * kappa C₆ P / P.α * sph P ≤
      C₆ * ((N * d : ℕ) : ℝ) * κ / α * ((m + log (2 / δ)) * N) ^ ((1 : ℝ) / 4) / sqrt δ := by
    rw [hsq, hn, ← mul_div_assoc]
    gcongr
  have hR' := monoRedS hm Ce c P hF hR
  have hE := hR' s hs hadm (by
    show 0.9 * δ ≤ mean (W.DS c k q m α) s
    linarith)
  have hle : ε ≤ eps Ce (sphPar P) := by
    rw [hε']
    apply eps_le_of_logX hb hbs
    have h1 := logX_sph_le hb hN1
    have h2 := logX_pos hb
    nlinarith
  exact hm c d _ _ _ _ hle le_rfl hE

end SWorld
end MlweH
