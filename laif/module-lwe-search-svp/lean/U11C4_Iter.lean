import Mathlib
import MlweH0
import MlweJ
/-! The iteration of Theorem 5(a) with the one-round statement restricted to the radii that the
proof uses.

The one-round statement `Prop22` of the module `MlweH0` grants the step `r ↦ 1/s` for every width
`s` with `1/s ≤ r/√2`.  For a concrete lattice this is too strong, since vectors of arbitrarily
small norm cannot exist.  The proof only runs rounds at radii `r ≥ q` (smoothing scale `ϱ = r/q ≥ 1`)
with the width `s(ϱ)` of step 6.  `Prop22Fl` is the one-round statement for exactly these rounds.
It is implied by `Prop22`, and it is satisfiable in a concrete lattice world (module
`U11C4_Lattice`).

* `iter_floor`        abstract iteration: contraction `ct ≤ 1/√2`, rounds at radii `≥ q`.
* `Prop22Fl`          the restricted one-round hypothesis.
* `prop22Fl_of_prop22` the restricted statement follows from the unrestricted one.
* `iterCore_worldFl`  `IterCore` from `Prop22Fl`.
* `cor6Spec_worldFl`  `Cor6Spec` from `Prop22Fl`. -/
open Real MlweC MlweE MlweH

namespace U11C4

/-- Abstract iteration.  If every round at a radius `r ≥ q` with `Good r` gives `Good (ct * r)`,
where `0 < ct ≤ 1/√2`, and `Good` is monotone and holds at some radius, then `Good (ct * q)`. -/
theorem iter_floor {Good : ℝ → Prop} {ct q r0 : ℝ} (hct0 : 0 < ct) (hct : ct ≤ 1 / sqrt 2)
    (hq : 0 < q) (hr0 : 0 < r0)
    (hmono : ∀ r r', 0 < r → r ≤ r' → Good r → Good r')
    (hG : ∀ r, q ≤ r → Good r → Good (ct * r)) (h0 : Good r0) : Good (ct * q) := by
  have hct1 : ct < 1 := by
    have : 1 / sqrt 2 < 1 := by
      rw [div_lt_one (by positivity)]
      rw [show (1 : ℝ) = sqrt 1 by simp]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  set r1 := max r0 q with hr1
  have hr1pos : 0 < r1 := lt_max_of_lt_left hr0
  have hG1 : Good r1 := hmono r0 r1 hr0 (le_max_left _ _) h0
  have hex : ∃ I : ℕ, ct ^ I * r1 ≤ q := by
    have ht := tendsto_pow_atTop_nhds_zero_of_lt_one hct0.le hct1
    have := (ht.mul_const r1).eventually (ge_mem_nhds (show (0 : ℝ) * r1 < q by simpa using hq))
    obtain ⟨I, hI⟩ := this.exists
    exact ⟨I, hI⟩
  classical
  set I := Nat.find hex with hI
  have hIle : ct ^ I * r1 ≤ q := Nat.find_spec hex
  have hgood : ∀ i, i ≤ I → Good (ct ^ i * r1) := by
    intro i
    induction i with
    | zero => intro _; simpa using hG1
    | succ i ih =>
      intro hi
      have hlt : i < I := hi
      have hnot : ¬ ct ^ i * r1 ≤ q := Nat.find_min hex hlt
      push_neg at hnot
      have := hG (ct ^ i * r1) hnot.le (ih hlt.le)
      rw [pow_succ]
      convert this using 1; ring
  have hGI := hgood I le_rfl
  have hpos : 0 < ct ^ I * r1 := by positivity
  have hq1 : Good q := hmono _ _ hpos hIle hGI
  exact hG q le_rfl hq1

variable {W : SWorld}

/-- Restricted one-round statement: for solvers as in `Prop22` and rounds at radii `r ≥ q`,
`1/s(r/q) ≤ r/√2` and `OutW r` give `OutW (1/s(r/q))`, where `s` is the error width of step 6 with
the constant `C1`. -/
def Prop22Fl (W : SWorld) (C1 Ce : ℝ) : Prop :=
  ∀ c P, Cond c P → ∀ s : W.Ωs c P.k P.q P.m → ℝ, IsSolver s → W.Adm c P.k P.q P.m s →
    0.89 * P.δ ≤ mean (W.DG c P.k P.q P.m P.α) s → ∀ r : ℝ, (P.q : ℝ) ≤ r →
      1 / sw C1 (kappa Ce P) P (r / P.q) ≤ r / sqrt 2 →
      W.OutW c P.d (eps Ce P) r → W.OutW c P.d (eps Ce P) (1 / sw C1 (kappa Ce P) P (r / P.q))

lemma sw_pos {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) {c : ℕ} {P : Par} (hc : Cond c P)
    {r : ℝ} (hr : 0 < r) : 0 < sw C1 (kappa Ce P) P (r / P.q) := by
  have hb := hc.2.2
  have hκ := kappa_pos hb hCe
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hn : (0 : ℝ) < P.n := by
    have := hb.2.2.2.2.1; exact_mod_cast (by omega : 0 < P.n)
  have hq : (0 : ℝ) < P.q := by
    have := hb.2.2.2.1; exact_mod_cast (by omega : 0 < P.q)
  unfold sw
  have := Real.sqrt_pos.2 hn
  positivity

/-- `Prop22` implies `Prop22Fl`. -/
theorem prop22Fl_of_prop22 {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (h : W.Prop22 Ce) :
    Prop22Fl W C1 Ce := by
  intro c P hc s hs ha hE r hqr hr hO
  have hq : (0 : ℝ) < P.q := by
    have := (hc.2.2).2.2.2.1; exact_mod_cast (by omega : 0 < P.q)
  have hr0 : 0 < r := lt_of_lt_of_le hq hqr
  have hsw := sw_pos hC1 hCe hc hr0
  exact h c P hc s hs ha hE r _ hr0 hsw hr hO

/-- `IterCore` from the restricted one-round statement. -/
theorem iterCore_worldFl {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hm : W.OutMonoW)
    (hI : W.InitOut) (h22 : Prop22Fl W C1 Ce) : IterCore (W.Red Ce) C1 Ce := by
  intro c P hc hR s hs ha hE
  have hb := hc.2.2
  have hα : 0 < P.α := hb.2.2.2.2.2.2.1
  have hq2 : 2 ≤ P.q := hb.2.2.2.1
  have hn2 : (2 : ℝ) ≤ P.n := by exact_mod_cast hb.2.2.2.2.1
  have hq : (0 : ℝ) < P.q := by positivity
  have hn : (0 : ℝ) < P.n := by linarith
  have hκ : 0 < kappa Ce P := kappa_pos hb hCe
  set κ := kappa Ce P with hκdef
  set ct := MlweB.contr C1 (P.n : ℝ) κ P.α (P.q : ℝ) with hct
  have hctpos : 0 < ct := by rw [hct]; unfold MlweB.contr; positivity
  have hcle : ct ≤ 1 / sqrt 2 := by
    have := hR 1 one_pos
    rw [MlweG.inv_sw_eq_contr hα hq2] at this
    simpa using this
  obtain ⟨r0, hr0, h0⟩ := hI c P.d (eps Ce P)
  have hmono : ∀ r r' : ℝ, 0 < r → r ≤ r' → W.OutW c P.d (eps Ce P) r →
      W.OutW c P.d (eps Ce P) r' := fun r r' _ hrr h =>
    hm c P.d _ _ r r' le_rfl hrr h
  have hround : ∀ r : ℝ, (P.q : ℝ) ≤ r → W.OutW c P.d (eps Ce P) r →
      W.OutW c P.d (eps Ce P) (ct * r) := by
    intro r hqr hO
    have hr0 : 0 < r := lt_of_lt_of_le hq hqr
    have e := MlweG.inv_sw_eq_contr (C1 := C1) (κ := κ) hα hq2 r
    have hOK := hR r hr0
    rw [e] at hOK
    have := h22 c P hc s hs ha hE r hqr (by rw [e]; exact hOK) hO
    rwa [e] at this
  have hfin := iter_floor (Good := W.OutW c P.d (eps Ce P)) hctpos hcle hq hr0 hmono hround h0
  have h1 : 1 / sw C1 κ P 1 = ct * P.q := by
    have := MlweG.inv_sw_eq_contr (C1 := C1) (κ := κ) hα hq2 (P.q : ℝ)
    rwa [div_self hq.ne'] at this
  rw [h1]
  have hsq1 : (1 : ℝ) ≤ sqrt (2 * P.n) := by
    rw [show (1 : ℝ) = sqrt 1 by simp]
    exact Real.sqrt_le_sqrt (by linarith)
  have hpos : 0 < ct * P.q := by positivity
  exact hmono _ _ (by positivity) (by nlinarith) hfin

section SW
open MlweH.SWorld
/-- **`Cor6Spec`** for the interface of the world, with the restricted one-round statement. -/
theorem cor6Spec_worldFl {C1 Ce : ℝ} (hC1 : 0 < C1) (hCe : 0 < Ce) (hW : W.WorldOK)
    (hP : W.PinskerAll) (hK : W.GaussKL) (hm : W.OutMonoW) (hI : W.InitOut)
    (h22 : Prop22Fl W C1 Ce) :
    ∃ C₆ : ℝ, 1 ≤ C₆ ∧ MlweD.Cor6Spec W.iface C₆ := by
  have hIt := iterCore_worldFl hC1 hCe hm hI h22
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

end SW

end U11C4
