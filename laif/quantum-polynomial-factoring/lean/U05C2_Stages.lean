import Mathlib
import U05C2_Sizes

/-!
# Cost of the stages

Per-node bounds for the splitting recursion (`callCost`, `leafCost`) and for the nodes of the large-degree
recursion (`nodeCostL`), in the form `d * unit(n, L)`, and the sums over the levels.
-/

namespace U05C2
open Polynomial Filter Topology

theorem Bnd.nonneg {e : ℝ} {F : ℕ → ℝ → ℝ} (h : Bnd e F) {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 2 ≤ L) : 0 ≤ F n L := by
  obtain ⟨C, hC⟩ := h
  obtain ⟨K, hK, hF⟩ := hC 1 one_pos
  exact (hF n hn L hL).1

/-- The unit functions extracted from the cited cost statements. -/
structure UData (P : Prims) where
  Uar : ℕ → ℝ → ℝ
  Ufr : ℕ → ℝ → ℝ
  Udd : ℕ → ℝ → ℝ
  Uo : ℕ → ℝ → ℝ
  Us : ℕ → ℝ → ℝ
  Uf : ℕ → ℝ → ℝ
  Uq : ℕ → ℝ → ℝ
  b_ar : Bnd 0 Uar
  b_fr : Bnd 0 Ufr
  b_dd : Bnd 0 Udd
  b_o : Bnd 0 Uo
  b_s : Bnd 0 Us
  b_f : Bnd 0 Uf
  b_q : Bnd 0 Uq
  mc : ∀ n d : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 2 ≤ L → 0 ≤ P.Cmc d L ∧ P.Cmc d L ≤ d * Uar n L
  mul : ∀ n d : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 2 ≤ L → 0 ≤ P.Cmul d L ∧ P.Cmul d L ≤ d * Uar n L
  fr : ∀ n d B : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 2 ≤ L → 0 ≤ P.Cfrob d B L ∧ P.Cfrob d B L ≤ d * Ufr n L * ((B : ℝ) + 1)
  dd : ∀ n d B : ℕ, ∀ L : ℝ, 1 ≤ d → d ≤ n → 1 ≤ B → 2 ≤ L → 0 ≤ P.Cddf d n B L ∧ P.Cddf d n B L ≤ d * B * Udd n L
  ord : ∀ n m ℓ : ℕ, ∀ L : ℝ, 1 ≤ m → m ≤ n → 1 ≤ ℓ → 2 ≤ L → 0 ≤ P.Cord m ℓ L ∧ P.Cord m ℓ L ≤ m * ℓ * Uo n L
  stp : ∀ n m ℓ : ℕ, ∀ L : ℝ, 1 ≤ m → m ≤ n → 1 ≤ ℓ → 2 ≤ L → 0 ≤ P.Cstep m ℓ L ∧ P.Cstep m ℓ L ≤ m * ℓ * Us n L
  fac : ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → 0 ≤ P.Cfac n L ∧ P.Cfac n L ≤ n * Uf n L
  sq : ∀ n : ℕ, ∀ L : ℝ, 1 ≤ n → 2 ≤ L → 0 ≤ P.Csq n L ∧ P.Csq n L ≤ n * Uq n L
  rops : Bnd 1 (fun N _ => P.Rops N)
  p1 : 0 < P.pc1 ∧ P.pc1 ≤ 1
  p2 : 0 < P.pc2 ∧ P.pc2 ≤ 1

/-- The cited statements give unit functions. -/
theorem Cited.udata {P : Prims} (h : Cited P) : Nonempty (UData P) := by
  obtain ⟨Uar, b_ar, har⟩ := h.arith
  obtain ⟨Ufr, b_fr, hfr⟩ := h.frob
  obtain ⟨⟨Udd, b_dd, hdd⟩, hp2⟩ := h.ddf
  obtain ⟨⟨Uo, b_o, hor⟩, hp1⟩ := h.order
  obtain ⟨Us, b_s, hst⟩ := h.step
  obtain ⟨Uf, b_f, hfa⟩ := h.facord
  obtain ⟨Uq, b_q, hsq⟩ := h.sqedf
  exact ⟨⟨Uar, Ufr, Udd, Uo, Us, Uf, Uq, b_ar, b_fr, b_dd, b_o, b_s, b_f, b_q,
    fun n d L h1 h2 h3 => (har n d L h1 h2 h3).1, fun n d L h1 h2 h3 => (har n d L h1 h2 h3).2,
    hfr, hdd, hor, hst, hfa, hsq, h.multi, ⟨hp1.1, hp1.2⟩, ⟨hp2.1, hp2.2⟩⟩⟩

section
variable {P : Prims} (U : UData P) {α β : ℝ} {prep : ℕ → ℕ → ℝ} (D : DivisorData α β prep)

theorem bitB_pos (t : ℕ) : 1 ≤ bitB D t := by unfold bitB; omega

theorem lenProd_pos (ts : List Tri) (h : ∀ p ∈ ts, 1 ≤ p.2.2) : 1 ≤ lenProd ts := by
  unfold lenProd
  induction ts with
  | nil => simp
  | cons p r ih =>
    simp only [List.map_cons, List.prod_cons]
    have h1 := h p (by simp)
    have h2 := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    have := Nat.mul_le_mul h1 h2
    simpa using this

/-- The unit cost of a call of the splitting recursion, for `t ≥ t0`. -/
noncomputable def callU (c b N : ℝ) (R : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  (2 * c * b + 2 * c * N) * U.Uar n L + 2 * c * U.Ufr n L * (b + 1) + (R + 4 * N + 4) * U.Uar n L + 2 * U.Uar n L

theorem callCost_le {t n d : ℕ} {L : ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hRops : 0 ≤ P.Rops (sizeProg D t)) :
    callCost P D t d L ≤ d * callU U (numProg D t) (bitB D t) (sizeProg D t) (P.Rops (sizeProg D t)) n L := by
  unfold callCost callU
  obtain ⟨_, hmc⟩ := U.mc n d L hd1 hdn hL
  obtain ⟨_, hmul⟩ := U.mul n d L hd1 hdn hL
  obtain ⟨_, hfr⟩ := U.fr n d (bitB D t) L hd1 hdn hL
  have c0 : (0 : ℝ) ≤ numProg D t := by positivity
  have b0 : (0 : ℝ) ≤ bitB D t := by positivity
  have N0 : (0 : ℝ) ≤ sizeProg D t := by positivity
  have h1 : (2 * (numProg D t : ℝ) * bitB D t + 2 * numProg D t * sizeProg D t) * P.Cmc d L ≤
      (2 * (numProg D t : ℝ) * bitB D t + 2 * numProg D t * sizeProg D t) * (d * U.Uar n L) :=
    mul_le_mul_of_nonneg_left hmc (by positivity)
  have h2 : 2 * (numProg D t : ℝ) * P.Cfrob d (bitB D t) L ≤ 2 * numProg D t * (d * U.Ufr n L * ((bitB D t : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_left hfr (by positivity)
  have h3 : ((P.Rops (sizeProg D t)) + 4 * (sizeProg D t : ℝ) + 4) * P.Cmul d L ≤
      ((P.Rops (sizeProg D t)) + 4 * (sizeProg D t : ℝ) + 4) * (d * U.Uar n L) :=
    mul_le_mul_of_nonneg_left hmul (by positivity)
  have h4 : 2 * P.Cmul d L ≤ 2 * (d * U.Uar n L) := by linarith
  nlinarith [h1, h2, h3, h4]

/-- The unit cost of a leaf. -/
noncomputable def leafU (P : Prims) (b : ℝ) (n : ℕ) (L : ℝ) : ℝ :=
  (1 / P.pc2) * (b * U.Udd n L + ((Nat.log 2 n : ℝ) + 2) ^ 2 * (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L))
    + b * ((Nat.log 2 n : ℝ) + 1)

theorem leafCost_le {t n d : ℕ} {L : ℝ} (hd1 : 1 ≤ d) (hdn : d ≤ n) (hL : 2 ≤ L) (hn : 1 ≤ n) :
    leafCost P D t n d L ≤ d * leafU U P (bitB D t) n L := by
  unfold leafCost leafU
  have hB := bitB_pos D t
  obtain ⟨_, hdd⟩ := U.dd n d (bitB D t) L hd1 hdn hB hL
  obtain ⟨_, hfr⟩ := U.fr n d (Nat.log 2 d + 1) L hd1 hdn hL
  obtain ⟨_, hmul⟩ := U.mul n d L hd1 hdn hL
  have hlog : (Nat.log 2 d : ℝ) ≤ Nat.log 2 n := by exact_mod_cast Nat.log_mono_right hdn
  have u1 : 0 ≤ U.Ufr n L := U.b_fr.nonneg hn hL
  have u2 : 0 ≤ U.Uar n L := U.b_ar.nonneg hn hL
  have u3 : 0 ≤ U.Udd n L := U.b_dd.nonneg hn hL
  have hp2 := U.p2
  have hb : (0 : ℝ) ≤ bitB D t := by positivity
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have hl0 : (0 : ℝ) ≤ Nat.log 2 d := by positivity
  have hfr' : P.Cfrob d (Nat.log 2 d + 1) L ≤ d * (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2)) := by
    refine hfr.trans ?_
    push_cast
    have : (Nat.log 2 d : ℝ) + 1 + 1 ≤ (Nat.log 2 n : ℝ) + 2 := by linarith
    nlinarith [mul_nonneg hd0 u1]
  have hchk : P.Cfrob d (Nat.log 2 d + 1) L + P.Cmul d L ≤ d * (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L) := by
    nlinarith
  have hsq : ((Nat.log 2 d : ℝ) + 2) ^ 2 ≤ ((Nat.log 2 n : ℝ) + 2) ^ 2 := by
    apply pow_le_pow_left₀ (by positivity); linarith
  have hc0 : 0 ≤ P.Cfrob d (Nat.log 2 d + 1) L + P.Cmul d L := by
    have := (U.fr n d (Nat.log 2 d + 1) L hd1 hdn hL).1
    have := (U.mul n d L hd1 hdn hL).1
    linarith
  have hmain : P.Cddf d n (bitB D t) L + ((Nat.log 2 d : ℝ) + 2) ^ 2 * (P.Cfrob d (Nat.log 2 d + 1) L + P.Cmul d L)
      ≤ d * (bitB D t * U.Udd n L + ((Nat.log 2 n : ℝ) + 2) ^ 2 *
        (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L)) := by
    have e1 : ((Nat.log 2 d : ℝ) + 2) ^ 2 * (P.Cfrob d (Nat.log 2 d + 1) L + P.Cmul d L) ≤
        ((Nat.log 2 n : ℝ) + 2) ^ 2 * (d * (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L)) :=
      mul_le_mul hsq hchk hc0 (by positivity)
    nlinarith [hdd]
  have e2 : (1 / P.pc2) * (P.Cddf d n (bitB D t) L + ((Nat.log 2 d : ℝ) + 2) ^ 2 * (P.Cfrob d (Nat.log 2 d + 1) L + P.Cmul d L)) ≤
      (1 / P.pc2) * (d * (bitB D t * U.Udd n L + ((Nat.log 2 n : ℝ) + 2) ^ 2 *
        (U.Ufr n L * ((Nat.log 2 n : ℝ) + 2) + U.Uar n L))) :=
    mul_le_mul_of_nonneg_left hmain (by have := hp2.1; positivity)
  have e3 : (d : ℝ) * bitB D t * ((Nat.log 2 d : ℝ) + 1) ≤ d * (bitB D t * ((Nat.log 2 n : ℝ) + 1)) := by
    have : (Nat.log 2 d : ℝ) + 1 ≤ (Nat.log 2 n : ℝ) + 1 := by linarith
    nlinarith [mul_nonneg hd0 hb]
  nlinarith [e2, e3]

/-! ### Sums over the levels -/

variable {K : Type*} [Field K]

theorem sum_le_mul_of_le (l : List ℕ) (X : ℕ → ℝ) (u : ℝ) (h : ∀ d ∈ l, X d ≤ d * u) :
    (l.map X).sum ≤ ((l.sum : ℕ) : ℝ) * u := by
  induction l with
  | nil => simp
  | cons d l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    have := h d (by simp)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    nlinarith

/-- Every level of a chain below a monic `f` of degree at most `n` has total degree at most `n`. -/
theorem level_deg_sum_le {f : K[X]} (hf : f.Monic) {n : ℕ} (hdeg : f.natDegree ≤ n)
    {lv0 : List K[X]} {lvs : List (List K[X])} (hroot : lv0.prod ∣ f) (hch : ChainFrom lv0 lvs)
    (hmon : ∀ lv ∈ lvs, ∀ a ∈ lv, a.Monic ∧ a ≠ 1) :
    ∀ lv ∈ lvs, (lv.map natDegree).sum ≤ n := by
  intro lv hlv
  have hdvd : lv.prod ∣ f := (chain_prod_dvd hch lv hlv).trans hroot
  rw [natDegree_sum_eq (fun a ha => (hmon lv hlv a ha).1)]
  exact (natDegree_le_of_dvd hdvd hf.ne_zero).trans hdeg

theorem one_le_natDegree {a : K[X]} (h : a.Monic ∧ a ≠ 1) : 1 ≤ a.natDegree := by
  by_contra hc
  have : a.natDegree = 0 := by omega
  exact h.2 ((Polynomial.Monic.natDegree_eq_zero h.1).1 this)

/-- Sum over a level, in terms of the degrees. -/
theorem level_sum_le {lv : List K[X]} (X : ℕ → ℝ) (u : ℝ) (h : ∀ a ∈ lv, X a.natDegree ≤ a.natDegree * u) :
    (lv.map fun a => X a.natDegree).sum ≤ ((lv.map natDegree).sum : ℕ) * u := by
  have := sum_le_mul_of_le (lv.map natDegree) X u (by
    intro d hd; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd; exact h a ha)
  rw [List.map_map] at this
  exact this

/-! ### The large-degree nodes -/

theorem one_le_ell (n t : ℕ) : 1 ≤ PolyFactor.ell n t := by unfold PolyFactor.ell; omega

theorem nodeCostL_le {n t m : ℕ} {L : ℝ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hL : 2 ≤ L) (hn : 1 ≤ n) :
    nodeCostL P n t m L ≤ m * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L) + n * U.Uf n L := by
  unfold nodeCostL
  have hell := one_le_ell n t
  obtain ⟨_, ho⟩ := U.ord n m (PolyFactor.ell n t) L hm1 hmn hell hL
  obtain ⟨_, hs⟩ := U.stp n m (PolyFactor.ell n t) L hm1 hmn hell hL
  obtain ⟨_, hf⟩ := U.fac n L hn hL
  obtain ⟨hp0, hp1⟩ := U.p1
  have hrep : repeatCost P.pc1 (P.Cord m (PolyFactor.ell n t) L) = P.Cord m (PolyFactor.ell n t) L / P.pc1 :=
    repeatCost_eq hp0 hp1 _
  rw [hrep]
  have : P.Cord m (PolyFactor.ell n t) L / P.pc1 ≤ (m * (PolyFactor.ell n t) * U.Uo n L) / P.pc1 :=
    div_le_div_of_nonneg_right ho hp0.le
  have e : (m : ℝ) * (PolyFactor.ell n t) * U.Uo n L / P.pc1 = m * (PolyFactor.ell n t) * (U.Uo n L / P.pc1) := by
    ring
  nlinarith

theorem sum_affine (l : List K[X]) (x y : ℝ) :
    (l.map fun a => ((a.natDegree : ℝ) * x + y)).sum = ((l.map natDegree).sum : ℕ) * x + l.length * y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_succ] at ih ⊢
    rw [ih]; ring

/-- A level of the large-degree recursion costs at most `n ℓ V + (n / t) n U_f`. -/
theorem largeLevel_cost_le {n t : ℕ} {L : ℝ} (ht : 1 ≤ t) (hL : 2 ≤ L) (hn : 1 ≤ n) {lv : List K[X]}
    (hmon : ∀ a ∈ lv, a.Monic ∧ a ≠ 1) (hbig : ∀ a ∈ lv, t < a.natDegree)
    (hsum : (lv.map natDegree).sum ≤ n) :
    (lv.map fun a => nodeCostL P n t a.natDegree L).sum ≤
      n * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L) + ((n : ℝ) / t) * (n * U.Uf n L) := by
  have hdeg : ∀ a ∈ lv, a.natDegree ≤ n := fun a ha =>
    (List.le_sum_of_mem (List.mem_map_of_mem (f := natDegree) ha)).trans hsum
  have u1 : 0 ≤ U.Uo n L / P.pc1 + U.Us n L := by
    have := U.b_o.nonneg hn hL; have := U.b_s.nonneg hn hL; have := U.p1.1; positivity
  have u2 : 0 ≤ U.Uf n L := U.b_f.nonneg hn hL
  set V := U.Uo n L / P.pc1 + U.Us n L
  -- pointwise
  have hpt : ∀ a ∈ lv, nodeCostL P n t a.natDegree L ≤
      a.natDegree * ((PolyFactor.ell n t : ℕ) * V) + U.Uf n L * n := by
    intro a ha
    have := nodeCostL_le U (n := n) (t := t) (one_le_natDegree (hmon a ha)) (hdeg a ha) hL hn
    nlinarith
  have hsumle : (lv.map fun a => nodeCostL P n t a.natDegree L).sum ≤
      (lv.map fun a => (a.natDegree * ((PolyFactor.ell n t : ℕ) * V) + U.Uf n L * n)).sum :=
    PolyFactor.sum_map_le _ _ _ hpt
  rw [sum_affine] at hsumle
  have hlen : ((lv.length : ℕ) : ℝ) * t ≤ n := by
    have h1 := PolyFactor.length_mul_succ_le t (lv.map natDegree) (by
      intro d hd; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hd; exact hbig a ha)
    simp only [List.length_map] at h1
    have h2 : lv.length * t ≤ n := by nlinarith
    exact_mod_cast h2
  have ht0 : (0 : ℝ) < t := by exact_mod_cast ht
  have hlen' : ((lv.length : ℕ) : ℝ) ≤ n / t := by rw [le_div_iff₀ ht0]; exact hlen
  have hsn : (((lv.map natDegree).sum : ℕ) : ℝ) ≤ n := by exact_mod_cast hsum
  have hv0 : 0 ≤ (PolyFactor.ell n t : ℝ) * V := by positivity
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hfn : 0 ≤ U.Uf n L * n := by positivity
  calc _ ≤ _ := hsumle
    _ ≤ n * ((PolyFactor.ell n t : ℝ) * V) + (n / t) * (U.Uf n L * n) := by
        gcongr
    _ = _ := by ring

theorem sum_le_length_mul {ι : Type*} (l : List ι) (f : ι → ℝ) (c : ℝ) (h : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    have := h x (by simp)
    have := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    nlinarith

theorem callU_nonneg {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL : 2 ≤ L) {c b N R : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b)
    (hN : 0 ≤ N) (hR : 0 ≤ R) : 0 ≤ callU U c b N R n L := by
  unfold callU
  have := U.b_ar.nonneg hn hL; have := U.b_fr.nonneg hn hL
  positivity

theorem leafU_nonneg {n : ℕ} {L : ℝ} (hn : 1 ≤ n) (hL : 2 ≤ L) {b : ℝ} (hb : 0 ≤ b) :
    0 ≤ leafU U P b n L := by
  unfold leafU
  have := U.b_ar.nonneg hn hL; have := U.b_fr.nonneg hn hL; have := U.b_dd.nonneg hn hL
  have := U.p2.1
  positivity

/-- The bound for the whole run. -/
noncomputable def mainBound (n t c7 G : ℕ) (L : ℝ) : ℝ :=
  n * U.Uq n L + prep n t + preCost D t n
    + n * callU U (numProg D t) (bitB D t) (sizeProg D t) (P.Rops (sizeProg D t)) n L
    + ((Nat.log 2 G + 2 : ℕ) : ℝ) * (n * (callU U (numProg D t) (bitB D t) (sizeProg D t) (P.Rops (sizeProg D t)) n L
        + leafU U P (bitB D t) n L))
    + ((c7 * (Nat.log 2 n + 1) : ℕ) : ℝ) * (n * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L)
        + ((n : ℝ) / t) * (n * U.Uf n L))

theorem mainCost_le {n t G c7 : ℕ} (run : Run K n t G c7) {L : ℝ} (ht : 1 ≤ t) (hL : 2 ≤ L) (hn : 1 ≤ n)
    (hRops : 0 ≤ P.Rops (sizeProg D t)) (hprep : 0 ≤ prep n t) :
    mainCost P D (prep := prep) run L ≤ mainBound U D n t c7 G L := by
  have hc0 : (0 : ℝ) ≤ numProg D t := by positivity
  have hb0 : (0 : ℝ) ≤ bitB D t := by positivity
  have hN0 : (0 : ℝ) ≤ sizeProg D t := by positivity
  set cU := callU U (numProg D t) (bitB D t) (sizeProg D t) (P.Rops (sizeProg D t)) n L with hcU
  set lU := leafU U P (bitB D t) n L with hlU
  have hcU0 : 0 ≤ cU := callU_nonneg U hn hL hc0 hb0 hN0 hRops
  have hlU0 : 0 ≤ lU := leafU_nonneg U hn hL hb0
  unfold mainCost mainBound
  obtain ⟨_, hsq⟩ := U.sq n L hn hL
  -- degrees of gs
  have hgs_deg : (run.gs.map natDegree).sum ≤ n := by
    rw [natDegree_sum_eq (fun a ha => (run.hgmon a ha).1)]
    exact (natDegree_le_of_dvd run.hgs run.hf.ne_zero).trans run.hdeg
  have hgs : (run.gs.map fun a => callCost P D t a.natDegree L).sum ≤ n * cU := by
    have h1 := level_sum_le (lv := run.gs) (fun d => callCost P D t d L) cU (by
      intro a ha
      have hd1 := one_le_natDegree (run.hgmon a ha)
      have hdn : a.natDegree ≤ n :=
        (List.le_sum_of_mem (List.mem_map_of_mem (f := natDegree) ha)).trans hgs_deg
      exact callCost_le U D hd1 hdn hL hn hRops)
    have h2 : (((run.gs.map natDegree).sum : ℕ) : ℝ) ≤ n := by exact_mod_cast hgs_deg
    nlinarith
  have hsmall : (run.lvsS.map fun lv => (lv.map fun a => callCost P D t a.natDegree L + leafCost P D t n a.natDegree L).sum).sum ≤
      ((Nat.log 2 G + 2 : ℕ) : ℝ) * (n * (cU + lU)) := by
    have hlev : ∀ lv ∈ run.lvsS, (lv.map fun a => callCost P D t a.natDegree L + leafCost P D t n a.natDegree L).sum ≤ n * (cU + lU) := by
      intro lv hlv
      have hsum := level_deg_sum_le run.hf run.hdeg (lv0 := run.gs) run.hgs run.chainS run.monS lv hlv
      have h1 := level_sum_le (lv := lv) (fun d => callCost P D t d L + leafCost P D t n d L) (cU + lU) (by
        intro a ha
        have hd1 := one_le_natDegree (run.monS lv hlv a ha)
        have hdn : a.natDegree ≤ n :=
          (List.le_sum_of_mem (List.mem_map_of_mem (f := natDegree) ha)).trans hsum
        have := callCost_le U D hd1 hdn hL hn hRops
        have := leafCost_le U D (t := t) hd1 hdn hL hn
        nlinarith)
      have h2 : (((lv.map natDegree).sum : ℕ) : ℝ) ≤ n := by exact_mod_cast hsum
      nlinarith
    calc _ ≤ (run.lvsS.length : ℝ) * (n * (cU + lU)) := sum_le_length_mul _ _ _ hlev
      _ ≤ _ := by
        have : (run.lvsS.length : ℝ) ≤ ((Nat.log 2 G + 2 : ℕ) : ℝ) := by exact_mod_cast run.depthS
        have : 0 ≤ (n : ℝ) * (cU + lU) := by positivity
        nlinarith
  have hrsmon : run.rs.prod.Monic := monic_list_prod' (fun a ha => (run.hrmon a ha).1)
  have hrs_deg : run.rs.prod.natDegree ≤ n := (natDegree_le_of_dvd run.hrs run.hf.ne_zero).trans run.hdeg
  have hlarge : (run.lvsL.map fun lv => (lv.map fun a => nodeCostL P n t a.natDegree L).sum).sum ≤
      ((c7 * (Nat.log 2 n + 1) : ℕ) : ℝ) * (n * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L)
        + ((n : ℝ) / t) * (n * U.Uf n L)) := by
    have hv := valid_level_of_chain hrsmon run.hbig hrs_deg (lv0 := run.rs) (dvd_refl _) run.chainL run.monL
    calc _ ≤ (run.lvsL.length : ℝ) * (n * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L)
        + ((n : ℝ) / t) * (n * U.Uf n L)) := by
          apply sum_le_length_mul
          intro lv hlv
          obtain ⟨hb, hs⟩ := hv lv hlv
          exact largeLevel_cost_le U ht hL hn (run.monL lv hlv) hb hs
      _ ≤ _ := by
        have h1 : (run.lvsL.length : ℝ) ≤ ((c7 * (Nat.log 2 n + 1) : ℕ) : ℝ) := by exact_mod_cast run.depthL
        have h2 : 0 ≤ (n : ℝ) * (PolyFactor.ell n t) * (U.Uo n L / P.pc1 + U.Us n L)
            + ((n : ℝ) / t) * (n * U.Uf n L) := by
          have := U.b_o.nonneg hn hL; have := U.b_s.nonneg hn hL; have := U.b_f.nonneg hn hL
          have := U.p1.1; positivity
        nlinarith
  linarith

end
end U05C2
