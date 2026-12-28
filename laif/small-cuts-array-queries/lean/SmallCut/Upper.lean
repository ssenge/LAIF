import SmallCut.Vertex

/-!
# The upper bounds (Theorems 1 to 5 and Corollary 6)

Every algorithm is a query program that sees the graph only through the answers. The only property of the
quantum search [7] that is used is `FindSpec`, part of `Oracle`. `c` is its constant, `n` the number of vertices,
`m` the number of edges and `clog 2 n = ⌈log₂ n⌉`.
-/

open Classical
open scoped ENNReal

namespace SmallCut

open QueryModel QueryModel.Prog

variable {V : Type} [Fintype V] [DecidableEq V]

/-! ## Cuts and flows -/

/-- The number of edges across `S`. -/
noncomputable def cutSize (G : SimpleGraph V) (S : Finset V) : ℕ := (cross G.Adj S).card

/-- The least cut size over the sets in `𝒮`. -/
noncomputable def cutVal (𝒮 : Finset (Finset V)) (G : SimpleGraph V) : ℕ :=
  if h : 𝒮.Nonempty then 𝒮.inf' h (cutSize G) else 0

/-- A set in `𝒮` of least cut size. -/
noncomputable def bestCut (𝒮 : Finset (Finset V)) (G : SimpleGraph V) : Finset V :=
  if h : 𝒮.Nonempty then Classical.choose (𝒮.exists_min_image (cutSize G) h) else ∅

theorem bestCut_spec {𝒮 : Finset (Finset V)} (h : 𝒮.Nonempty) (G : SimpleGraph V) :
    bestCut 𝒮 G ∈ 𝒮 ∧ cutSize G (bestCut 𝒮 G) = cutVal 𝒮 G := by
  unfold bestCut cutVal
  rw [dif_pos h, dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec (𝒮.exists_min_image (cutSize G) h)
  exact ⟨h1, le_antisymm (Finset.le_inf' _ _ h2) (Finset.inf'_le _ h1)⟩

theorem cutVal_le {𝒮 : Finset (Finset V)} {S : Finset V} (h : S ∈ 𝒮) (G : SimpleGraph V) :
    cutVal 𝒮 G ≤ cutSize G S := by
  unfold cutVal
  rw [dif_pos ⟨S, h⟩]
  exact Finset.inf'_le _ h

/-- The sets that define the edge connectivity. -/
noncomputable def cutsAll (V : Type) [Fintype V] : Finset (Finset V) :=
  Finset.univ.filter fun S => S.Nonempty ∧ Sᶜ.Nonempty

/-- The sets that contain `s` and not `t`. -/
noncomputable def cutsST (s t : V) : Finset (Finset V) := Finset.univ.filter fun S => s ∈ S ∧ t ∉ S

/-- The edge connectivity `λ`. -/
noncomputable def lam (G : SimpleGraph V) : ℕ := cutVal (cutsAll V) G

/-- `λ_st`. -/
noncomputable def lamST (s t : V) (G : SimpleGraph V) : ℕ := cutVal (cutsST s t) G

/-- `H` is a subgraph of `G` that keeps `min k |δ_G(S)|` edges across every set `S`. -/
def Cert (G H : SimpleGraph V) (k : ℕ) : Prop := H ≤ G ∧ ∀ S, min k (cutSize G S) ≤ cutSize H S

/-- **Lemma 1** for the forests of `Forests`. -/
theorem Forests.cert {G : SimpleGraph V} {Fs : ℕ → SimpleGraph V} {m : ℕ} (h : Forests G Fs m) :
    Cert G (Un Fs m) m := by
  refine ⟨h.le le_rfl, fun S => ?_⟩
  have hdisj : ∀ i j, i ≠ j → ∀ u v, (Fs i).Adj u v → ¬ (Fs j).Adj u v := by
    have key : ∀ i j, i < j → ∀ u v, (Fs i).Adj u v → ¬ (Fs j).Adj u v := by
      intro i j hij u v hi hj
      by_cases hjm : j < m
      · exact (h.forest j hjm).out u v hj (Un_adj.2 ⟨i, hij, hi⟩)
      · rw [h.rest j (by omega)] at hj; exact hj
    intro i j hij u v hi hj
    rcases lt_or_gt_of_ne hij with hl | hl
    · exact key i j hl u v hi hj
    · exact key j i hl u v hj hi
  have h1 := certificate G Fs m hdisj (fun i hi u v huv hn => (h.forest i hi).max u v huv
    (fun a => by obtain ⟨j, hj, a⟩ := Un_adj.1 a; exact hn j hj a)) S
  refine le_trans h1 (Finset.card_le_card (cross_mono (fun u v a => ?_) S))
  exact Un_adj.2 a

theorem cutSize_mono {G H : SimpleGraph V} (h : H ≤ G) (S : Finset V) : cutSize H S ≤ cutSize G S :=
  Finset.card_le_card (cross_mono (fun _ _ a => h a) S)

theorem Cert.val {G H : SimpleGraph V} {k : ℕ} (h : Cert G H k) {𝒮 : Finset (Finset V)}
    (hS : 𝒮.Nonempty) : min k (cutVal 𝒮 G) ≤ cutVal 𝒮 H ∧ cutVal 𝒮 H ≤ cutVal 𝒮 G := by
  constructor
  · obtain ⟨h1, h2⟩ := bestCut_spec hS H
    rw [← h2]
    exact le_trans (min_le_min le_rfl (cutVal_le h1 G)) (h.2 _)
  · obtain ⟨h1, h2⟩ := bestCut_spec hS G
    rw [← h2]
    exact le_trans (cutVal_le h1 H) (cutSize_mono h.1 _)

/-- A minimum cut of a certificate with value below `k` is a minimum cut of `G`. -/
theorem Cert.cut {G H : SimpleGraph V} {k : ℕ} (h : Cert G H k) {𝒮 : Finset (Finset V)}
    (hS : 𝒮.Nonempty) (hlt : cutVal 𝒮 H < k) :
    cutVal 𝒮 H = cutVal 𝒮 G ∧ bestCut 𝒮 H ∈ 𝒮 ∧ cutSize G (bestCut 𝒮 H) = cutVal 𝒮 G := by
  have hv := h.val hS
  have he : cutVal 𝒮 H = cutVal 𝒮 G := by omega
  obtain ⟨h1, h2⟩ := bestCut_spec hS H
  refine ⟨he, h1, ?_⟩
  have h3 := h.2 (bestCut 𝒮 H)
  have h4 := cutSize_mono h.1 (bestCut 𝒮 H)
  omega

theorem cutSize_single (G : SimpleGraph V) (v : V) : cutSize G {v} ≤ Fintype.card V - 1 := by
  unfold cutSize
  have : cross G.Adj {v} ⊆ ({v} : Finset V) ×ˢ ({v} : Finset V)ᶜ := Finset.filter_subset _ _
  refine le_trans (Finset.card_le_card this) ?_
  rw [Finset.card_product, Finset.card_compl]
  simp

theorem lam_cuts (hn : 2 ≤ Fintype.card V) (G : SimpleGraph V) :
    (cutsAll V).Nonempty ∧ lam G < Fintype.card V := by
  obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (show 1 < Fintype.card V by omega)
  have h : ({a} : Finset V) ∈ cutsAll V := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨a, by simp⟩, b, by simp [hab.symm]⟩
  refine ⟨⟨_, h⟩, ?_⟩
  have := le_trans (cutVal_le h G) (cutSize_single G a)
  unfold lam; omega

theorem lamST_cuts {s t : V} (hst : s ≠ t) (G : SimpleGraph V) :
    (cutsST s t).Nonempty ∧ lamST s t G < Fintype.card V := by
  have h : ({s} : Finset V) ∈ cutsST s t :=
    Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp, by simp [hst.symm]⟩
  refine ⟨⟨_, h⟩, ?_⟩
  have := le_trans (cutVal_le h G) (cutSize_single G s)
  have := Fintype.card_pos_iff.2 ⟨s⟩
  unfold lamST; omega

/-- An integral `s`-`t` flow with unit capacities on the edges of `G`. -/
structure IsFlow (G : SimpleGraph V) (s t : V) (f : V → V → ℤ) : Prop where
  anti : ∀ u v, f u v = -f v u
  cap : ∀ u v, |f u v| ≤ 1
  supp : ∀ u v, ¬ G.Adj u v → f u v = 0
  cons : ∀ v, v ≠ s → v ≠ t → ∑ u, f v u = 0

/-- The value of a flow. -/
def flowValue (s : V) (f : V → V → ℤ) : ℤ := ∑ u, f s u

/-- **Max-flow min-cut theorem** (integral form, unit capacities). -/
def MaxFlowMinCut (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) (s t : V), s ≠ t → ∃ f, IsFlow G s t f ∧ flowValue s f = lamST s t G

/-- A maximum flow of `H`, chosen classically. -/
noncomputable def maxFlow (H : SimpleGraph V) (s t : V) : V → V → ℤ :=
  if h : ∃ f, IsFlow H s t f ∧ flowValue s f = lamST s t H then Classical.choose h else 0

/-- No flow exceeds a cut. -/
theorem flow_le_cut {G : SimpleGraph V} {s t : V} {f : V → V → ℤ} (hf : IsFlow G s t f)
    {S : Finset V} (hs : s ∈ S) (ht : t ∉ S) : flowValue s f ≤ cutSize G S := by
  have h1 : flowValue s f = ∑ v ∈ S, ∑ u, f v u := by
    refine (Finset.sum_eq_single_of_mem (f := fun v => ∑ u, f v u) s hs fun v hv hne => ?_).symm
    exact hf.cons v hne (fun e => ht (e ▸ hv))
  have h2 : ∑ v ∈ S, ∑ u ∈ S, f v u = 0 := by
    have : ∑ v ∈ S, ∑ u ∈ S, f v u = -∑ v ∈ S, ∑ u ∈ S, f v u := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun b _ => hf.anti b a
    omega
  have h3 : flowValue s f = ∑ v ∈ S, ∑ u ∈ Sᶜ, f v u := by
    have : ∀ v, ∑ u, f v u = ∑ u ∈ S, f v u + ∑ u ∈ Sᶜ, f v u := fun v =>
      (Finset.sum_add_sum_compl S _).symm
    rw [h1, Finset.sum_congr rfl fun v _ => this v, Finset.sum_add_distrib, h2, zero_add]
  rw [h3, ← Finset.sum_product']
  have h4 : ∑ p ∈ S ×ˢ Sᶜ, f p.1 p.2 ≤ ∑ p ∈ S ×ˢ Sᶜ, (if G.Adj p.1 p.2 then (1 : ℤ) else 0) := by
    refine Finset.sum_le_sum fun p _ => ?_
    split_ifs with h
    · exact le_trans (le_abs_self _) (hf.cap _ _)
    · rw [hf.supp _ _ h]
  refine le_trans h4 (le_of_eq ?_)
  rw [Finset.sum_boole]
  rfl

theorem IsFlow.mono {G H : SimpleGraph V} (h : H ≤ G) {s t : V} {f : V → V → ℤ} (hf : IsFlow H s t f) :
    IsFlow G s t f :=
  ⟨hf.anti, hf.cap, fun u v a => hf.supp u v (fun x => a (h x)), hf.cons⟩

/-! ## Theorems 1, 2 and 3 -/

section
variable {c : ℕ} {arr : V → List V} {ans : (q : Qr V) → PMF (Rs q)} {G : SimpleGraph V}

theorem out_le {α : Type} {p : Prog (Qr V) Rs α} {post : α → ℕ → Prop} {ε δ : ℝ≥0∞}
    (h : Tri ans qc p post ε) (he : ε ≤ δ) :
    (eval ans qc p).toOuterMeasure {x | ¬ post x.1 x.2} ≤ δ :=
  le_trans h.toOuterMeasure he

theorem inv256_le : (256 : ℝ≥0∞)⁻¹ ≤ 4⁻¹ := ENNReal.inv_le_inv.2 (by norm_num)

/-- The program of Theorem 1, cut off at `certB c n k` queries. -/
noncomputable def thm1Prog (V : Type) [Fintype V] [DecidableEq V] (c k : ℕ) :
    Prog (Qr V) Rs (Option (ℕ × (ℕ → SimpleGraph V))) :=
  trunc qc ⌈certB c (Fintype.card V) k⌉₊ (certProg (fun _ _ => False) k)

/-- **Theorem 1.** For `1 ≤ k ≤ n`, with probability at least `3/4` the program returns maximal spanning
forests `F_1, …, F_k` (of `G` minus the earlier ones), whose union keeps `min k |δ_G(S)|` edges across every `S`;
and every run makes at most `⌈(120c+4) n k^{3/2} ⌈log₂ n⌉⌉` queries. -/
theorem theorem1 (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    CostLE qc (thm1Prog V c k) ⌈certB c (Fintype.card V) k⌉₊ ∧
    (eval ans qc (thm1Prog V c k)).toOuterMeasure
      {x | ¬ ∃ out, x.1 = some out ∧ Forests G out.2 k ∧ Cert G (Un out.2 k) k} ≤ 4⁻¹ := by
  refine ⟨trunc_costLE _ _, ?_⟩
  have h := certProg_tri O hL (fun _ _ => False) k k hn hk1 le_rfl hkn (Or.inr rfl)
  have h2 : Tri ans qc (certProg (fun _ _ => False) k)
      (fun r n => Forests G r.2 k ∧ n ≤ ⌈certB c (Fintype.card V) k⌉₊) 256⁻¹ := by
    refine h.mono (fun r n ⟨_, h2, h3, h4⟩ => ?_) le_rfl
    have he : r.1 = k := h3.resolve_left (fun x => x)
    rw [he] at h2
    exact ⟨h2, by exact_mod_cast le_trans h4 (Nat.le_ceil _)⟩
  have h3 := Tri.trunc (post := fun (r : ℕ × (ℕ → SimpleGraph V)) (_ : ℕ) => Forests G r.2 k)
    (B := ⌈certB c (Fintype.card V) k⌉₊) h2
  refine out_le (h3.mono (post' := fun o _ => ∃ out, o = some out ∧ Forests G out.2 k ∧
    Cert G (Un out.2 k) k) (fun o _ ⟨out, e, hF⟩ => ⟨out, e, hF, hF.cert⟩) le_rfl) inv256_le

/-- Rounds until the value of the union drops below the round number, then a minimum cut of the union. -/
noncomputable def cutProg (𝒮 : Finset (Finset V)) (B : ℕ) :
    Prog (Qr V) Rs (Option (SimpleGraph V)) :=
  trunc qc B ((certProg (fun H i => cutVal 𝒮 H < i) (Fintype.card V)).bind fun r =>
    Prog.pure (Un r.2 r.1))

theorem cutProg_spec (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V)
    (𝒮 : Finset (Finset V)) (hS : 𝒮.Nonempty) (hv : cutVal 𝒮 G < Fintype.card V) :
    Tri ans qc (cutProg 𝒮 ⌈certB c (Fintype.card V) (Fintype.card V)⌉₊)
      (fun o n => ∃ H, o = some H ∧ (∃ k, Cert G H k ∧ cutVal 𝒮 H < k) ∧
        (n : ℝ) ≤ certB c (Fintype.card V) (cutVal 𝒮 G + 1)) 256⁻¹ := by
  have h := certProg_tri O hL (fun H i => cutVal 𝒮 H < i) (Fintype.card V) (cutVal 𝒮 G + 1) hn
    (by omega) (by omega) (by omega) (Or.inl fun Fs hF => by
      have := (hF.cert.val hS).2
      omega)
  have h2 : Tri ans qc ((certProg (fun H i => cutVal 𝒮 H < i) (Fintype.card V)).bind fun r =>
        Prog.pure (Un r.2 r.1))
      (fun H n => ((∃ k, Cert G H k ∧ cutVal 𝒮 H < k) ∧
        (n : ℝ) ≤ certB c (Fintype.card V) (cutVal 𝒮 G + 1)) ∧
        n ≤ ⌈certB c (Fintype.card V) (Fintype.card V)⌉₊) 256⁻¹ := by
    refine Tri.map h (fun r n ⟨h1, h2, h3, h4⟩ => ?_)
    have hstop : cutVal 𝒮 (Un r.2 r.1) < r.1 := by
      rcases h3 with h3 | h3
      · exact h3
      · have hr : r.1 = cutVal 𝒮 G + 1 := by omega
        have := (h2.cert.val hS).2
        omega
    refine ⟨⟨⟨r.1, h2.cert, hstop⟩, h4⟩, ?_⟩
    have := le_trans h4 (certB_mono c (Fintype.card V) (show cutVal 𝒮 G + 1 ≤ Fintype.card V by omega))
    exact_mod_cast le_trans this (Nat.le_ceil _)
  exact Tri.trunc h2

/-- The program of Theorem 2. -/
noncomputable def thm2Prog (V : Type) [Fintype V] [DecidableEq V] (c : ℕ) :
    Prog (Qr V) Rs (Option (ℕ × Finset V)) :=
  (cutProg (cutsAll V) ⌈certB c (Fintype.card V) (Fintype.card V)⌉₊).bind fun o =>
    Prog.pure (o.map fun H => (lam H, bestCut (cutsAll V) H))

theorem costLE_bind_pure {α β : Type} {p : Prog (Qr V) Rs α} {f : α → β} {B : ℕ}
    (h : CostLE qc p B) : CostLE qc (p.bind fun a => Prog.pure (f a)) B := by
  induction h with
  | pure a n => exact CostLE.pure _ _
  | query q k n hq hk ih => exact CostLE.query _ _ _ hq ih

/-- **Theorem 2.** With probability at least `3/4` the program returns `λ` and a minimum cut, and makes at most
`(120c+4) n (λ+1)^{3/2} ⌈log₂ n⌉` queries; every run makes at most `⌈(120c+4) n^{5/2} ⌈log₂ n⌉⌉` queries. The
program does not know `λ`. -/
theorem theorem2 (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V) :
    CostLE qc (thm2Prog V c) ⌈certB c (Fintype.card V) (Fintype.card V)⌉₊ ∧
    (eval ans qc (thm2Prog V c)).toOuterMeasure
      {x | ¬ ∃ S, x.1 = some (lam G, S) ∧ S ∈ cutsAll V ∧ cutSize G S = lam G ∧
        (x.2 : ℝ) ≤ certB c (Fintype.card V) (lam G + 1)} ≤ 4⁻¹ := by
  refine ⟨costLE_bind_pure (trunc_costLE _ _), ?_⟩
  obtain ⟨hS, hv⟩ := lam_cuts hn G
  have h := cutProg_spec O hL hn _ hS hv
  refine out_le (p := thm2Prog V c) (post := fun o n => ∃ S, o = some (lam G, S) ∧ S ∈ cutsAll V ∧
    cutSize G S = lam G ∧ (n : ℝ) ≤ certB c (Fintype.card V) (lam G + 1))
    (Tri.map h fun o n ⟨H, e, ⟨k, hc, hlt⟩, hb⟩ => ?_) inv256_le
  obtain ⟨h1, h2, h3⟩ := hc.cut hS hlt
  refine ⟨bestCut (cutsAll V) H, ?_, h2, h3, hb⟩
  rw [e]
  simp only [Option.map_some, lam, h1]

/-- The program of Theorem 3. -/
noncomputable def thm3Prog (c : ℕ) (s t : V) :
    Prog (Qr V) Rs (Option (ℕ × Finset V × (V → V → ℤ))) :=
  (cutProg (cutsST s t) ⌈certB c (Fintype.card V) (Fintype.card V)⌉₊).bind fun o =>
    Prog.pure (o.map fun H => (lamST s t H, bestCut (cutsST s t) H, maxFlow H s t))

/-- The output of Theorems 3 and 5 is right: `λ_st`, a minimum `s`-`t` cut and a maximum `s`-`t` flow. -/
def STGood (G : SimpleGraph V) (s t : V) (out : ℕ × Finset V × (V → V → ℤ)) : Prop :=
  out.1 = lamST s t G ∧ (out.2.1 ∈ cutsST s t ∧ cutSize G out.2.1 = lamST s t G) ∧
  IsFlow G s t out.2.2 ∧ flowValue s out.2.2 = lamST s t G ∧
  ∀ f, IsFlow G s t f → flowValue s f ≤ flowValue s out.2.2

theorem stGood_of_cert (hmf : MaxFlowMinCut V) {H : SimpleGraph V} {s t : V} (hst : s ≠ t) {k : ℕ}
    (hc : Cert G H k) (hlt : lamST s t H < k) :
    STGood G s t (lamST s t H, bestCut (cutsST s t) H, maxFlow H s t) := by
  obtain ⟨hS, -⟩ := lamST_cuts hst G
  obtain ⟨h1, h2, h3⟩ := hc.cut hS hlt
  have hex := hmf H s t hst
  have hmax : IsFlow H s t (maxFlow H s t) ∧ flowValue s (maxFlow H s t) = lamST s t H := by
    unfold maxFlow; rw [dif_pos hex]; exact Classical.choose_spec hex
  have hval : flowValue s (maxFlow H s t) = lamST s t G := by
    rw [hmax.2]; exact_mod_cast h1
  refine ⟨h1, ⟨h2, h3⟩, hmax.1.mono hc.1, hval, fun f hf => ?_⟩
  change flowValue s f ≤ flowValue s (maxFlow H s t)
  obtain ⟨b1, b2⟩ := bestCut_spec hS G
  have hb := (Finset.mem_filter.1 b1).2
  have := flow_le_cut hf hb.1 hb.2
  rw [hval]
  unfold lamST; rwa [b2] at this

/-- **Theorem 3.** Given the max-flow min-cut theorem: with probability at least `3/4` the program returns
`f = λ_st`, a minimum `s`-`t` cut and a maximum `s`-`t` flow, and makes at most `(120c+4) n (f+1)^{3/2} ⌈log₂ n⌉`
queries; every run makes at most `⌈(120c+4) n^{5/2} ⌈log₂ n⌉⌉` queries. The program does not know `f`. -/
theorem theorem3 (hmf : MaxFlowMinCut V) (O : Oracle c arr ans) (hL : Lists G arr) (s t : V)
    (hst : s ≠ t) :
    CostLE qc (thm3Prog c s t) ⌈certB c (Fintype.card V) (Fintype.card V)⌉₊ ∧
    (eval ans qc (thm3Prog c s t)).toOuterMeasure
      {x | ¬ ∃ out, x.1 = some out ∧ STGood G s t out ∧
        (x.2 : ℝ) ≤ certB c (Fintype.card V) (lamST s t G + 1)} ≤ 4⁻¹ := by
  refine ⟨costLE_bind_pure (trunc_costLE _ _), ?_⟩
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨s, t, hst⟩
  obtain ⟨hS, hv⟩ := lamST_cuts hst G
  have h := cutProg_spec O hL hn _ hS hv
  refine out_le (p := thm3Prog c s t) (post := fun o n => ∃ out, o = some out ∧ STGood G s t out ∧
    (n : ℝ) ≤ certB c (Fintype.card V) (lamST s t G + 1))
    (Tri.map h fun o n ⟨H, e, ⟨k, hc, hlt⟩, hb⟩ => ?_) inv256_le
  exact ⟨_, by rw [e]; rfl, stGood_of_cert hmf hst hc hlt, hb⟩

/-- Theorem 1 followed by a classical test of the union. -/
noncomputable def kconnProg (V : Type) [Fintype V] [DecidableEq V] (c k : ℕ) :
    Prog (Qr V) Rs (Option Bool) :=
  (thm1Prog V c k).bind fun o => Prog.pure (o.map fun r => decide (k ≤ lam (Un r.2 k)))

/-- **`k`-edge-connectivity** (after Theorem 3): decided with `O(n k^{3/2} log n)` queries. -/
theorem k_edge_connectivity (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V) (k : ℕ)
    (hk1 : 1 ≤ k) (hkn : k ≤ Fintype.card V) :
    CostLE qc (kconnProg V c k) ⌈certB c (Fintype.card V) k⌉₊ ∧
    (eval ans qc (kconnProg V c k)).toOuterMeasure
      {x | x.1 ≠ some (decide (k ≤ lam G))} ≤ 4⁻¹ := by
  obtain ⟨h1, h2⟩ := theorem1 O hL hn k hk1 hkn
  refine ⟨costLE_bind_pure h1, ?_⟩
  have h3 : Tri ans qc (thm1Prog V c k)
      (fun o _ => ∃ out, o = some out ∧ Forests G out.2 k ∧ Cert G (Un out.2 k) k) 4⁻¹ := by
    refine le_trans (le_of_eq ?_) h2
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    dsimp only
    by_cases hx : ∃ out, x.1 = some out ∧ Forests G out.2 k ∧ Cert G (Un out.2 k) k
    · rw [if_pos hx, Set.indicator_apply, if_neg (by exact not_not_intro hx), mul_zero]
    · rw [if_neg hx, Set.indicator_apply, if_pos (by exact hx), mul_one]
  refine out_le (p := kconnProg V c k) (post := fun o _ => o = some (decide (k ≤ lam G)))
    (Tri.map h3 fun o n ⟨out, e, _, hc⟩ => ?_) le_rfl
  have hv := hc.val (lam_cuts hn G).1
  rw [e]
  simp only [Option.map_some, lam]
  refine congrArg some (decide_eq_decide.2 ?_)
  rcases le_total k (cutVal (cutsAll V) G) with h | h
  · rw [min_eq_left h] at hv; omega
  · rw [min_eq_right h] at hv; omega

/-! ## Theorem 4 -/

/-- Query all degrees, then scan, cut off at ten times the expected number of queries. -/
noncomputable def thm4Prog (V : Type) [Fintype V] [DecidableEq V] (c k : ℕ) :
    Prog (Qr V) Rs (Option (ScanSt V)) :=
  (askDeg Finset.univ.toList fun _ => 0).bind fun dg =>
    trunc qc ⌈10 * scanE c (ell (Fintype.card V)) k dg⌉₊
      (scan k dg (ell (Fintype.card V)) (Fintype.card V) (scan0 V))

theorem sum_length (hL : Lists G arr) : ∑ v, (arr v).length = 2 * G.edgeFinset.card := by
  rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← List.toFinset_card_of_nodup (hL.nodup v), ← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [hL.mem]

theorem ell_le (n : ℕ) (hn : 2 ≤ n) : (ell n : ℝ) ≤ 12 * Nat.clog 2 n := by
  have : (1 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast Nat.clog_pos (by norm_num : 1 < 2) hn
  unfold ell; push_cast; linarith

/-- `scanE` in terms of `m` and `n`. -/
theorem scanE_le (hL : Lists G arr) (hn : 2 ≤ Fintype.card V) (c k : ℕ) :
    scanE c (ell (Fintype.card V)) k (fun v => (arr v).length)
      ≤ 36 * c * Nat.clog 2 (Fintype.card V) * Real.sqrt (G.edgeFinset.card * Fintype.card V)
        + 3 * c * Real.sqrt (G.edgeFinset.card * Fintype.card V * k) := by
  set n := Fintype.card V with hn'
  set m := G.edgeFinset.card with hm
  have h2 : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have e1 : Real.sqrt (n * (2 * m : ℕ)) = Real.sqrt 2 * Real.sqrt (m * n) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
  have e2 : Real.sqrt ((2 * m : ℕ) * (k * n : ℕ)) = Real.sqrt 2 * Real.sqrt (m * n * k) := by
    rw [← Real.sqrt_mul (by norm_num)]; congr 1; push_cast; ring
  unfold scanE
  rw [sum_length hL, ← hm, ← hn', e1, e2]
  have hl := ell_le n hn
  have a1 : (ell n : ℝ) * (Real.sqrt 2 * Real.sqrt (m * n))
      ≤ 12 * Nat.clog 2 n * (3 / 2 * Real.sqrt (m * n)) :=
    mul_le_mul hl (mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)) (by positivity) (by positivity)
  have a2 : Real.sqrt 2 * Real.sqrt (m * n * k) ≤ 3 / 2 * Real.sqrt (m * n * k) :=
    mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg _)
  have := mul_le_mul_of_nonneg_left (add_le_add a1 a2) (show (0 : ℝ) ≤ 2 * c by positivity)
  linarith

theorem scan_err (n : ℕ) (hn : 2 ≤ n) : ((n * n : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ell n ≤ 256⁻¹ :=
  err_le n _ hn le_rfl

/-- **Theorem 4.** With probability at least `2/3` the program returns maximal spanning forests
`F_1, …, F_k` (of `G` minus the earlier ones); every run makes at most
`n + 360 c ⌈log₂ n⌉ √(mn) + 30 c √(mnk) + 1` queries. -/
theorem theorem4 (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V) (k : ℕ) :
    (∀ x ∈ (eval ans qc (thm4Prog V c k)).support, (x.2 : ℝ) ≤ Fintype.card V
      + 360 * c * Nat.clog 2 (Fintype.card V) * Real.sqrt (G.edgeFinset.card * Fintype.card V)
      + 30 * c * Real.sqrt (G.edgeFinset.card * Fintype.card V * k) + 1) ∧
    (eval ans qc (thm4Prog V c k)).toOuterMeasure
      {x | ¬ ∃ st, x.1 = some st ∧ ScanGood G k st ∧ Forests G st.Fs k ∧ Cert G (Un st.Fs k) k}
        ≤ 3⁻¹ := by
  set n := Fintype.card V with hn'
  set ℓ := ell n with hℓ
  set dg := fun v => (arr v).length with hdg
  set E := scanE c ℓ k dg with hE
  set B := ⌈10 * E⌉₊ with hB
  have hE0 : 0 ≤ E := scanE_nonneg _ _ _ _
  obtain ⟨htri, hcost⟩ := scan_run_spec (c := c) O hL k ℓ (by rw [hℓ]; unfold ell; omega)
  set p := scan k dg ℓ n (scan0 V) with hp
  constructor
  · intro x hx
    have hx' : x.2 ≤ n + B := by
      have key : ∀ x ∈ (eval ans qc (thm4Prog V c k)).support, x.2 ≤ n + B := by
        intro x hx
        have h0 : Ex ans qc (thm4Prog V c k) (fun _ m => if m ≤ n + B then 0 else 1) = 0 := by
          unfold thm4Prog
          rw [Ex_bind]
          obtain ⟨a, m, he, hdg', hm⟩ := askAll_det (ans := ans) (c := c) (arr := arr) O
          rw [he]
          subst hdg'
          rw [← nonpos_iff_eq_zero]
          refine le_trans (Ex_mono_on _ _ _ (g' := fun _ _ => 0) fun y hy => ?_) (by simp [Ex])
          have := cost_le_of_mem_support ans qc (trunc_costLE (cost := qc) p B) y hy
          split_ifs with hc
          · exact le_rfl
          · exact absurd (show y.2 + m ≤ n + B by omega) hc
        have hne : (eval ans qc (thm4Prog V c k)) x ≠ 0 := hx
        unfold Ex at h0
        rw [ENNReal.tsum_eq_zero] at h0
        have := (mul_eq_zero.1 (h0 x)).resolve_left hne
        by_contra hc
        change (if x.2 ≤ n + B then (0 : ℝ≥0∞) else 1) = 0 at this
        rw [if_neg hc] at this
        exact one_ne_zero this
      exact key x hx
    have h2 : (B : ℝ) ≤ 10 * E + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    have h3 := scanE_le hL hn c k
    rw [← hn', ← hℓ, ← hdg, ← hE] at h3
    have h4 : (x.2 : ℝ) ≤ n + B := by exact_mod_cast hx'
    linarith
  · have hgood : Tri ans qc (trunc qc B p)
        (fun o _ => ∃ st, o = some st ∧ ScanGood G k st) 3⁻¹ := by
      unfold Tri
      have h2 := le_trans (Ex_trunc_some (ans := ans) (cost := qc) p B
        (fun st _ => if ScanGood G k st then 0 else 1)) (le_trans htri (scan_err n hn))
      have h3 : Ex ans qc (trunc qc B p) (fun o _ => if o = none then 1 else 0) ≤ 10⁻¹ := by
        refine le_trans (Ex_trunc_none p B) ?_
        refine le_trans (Ex_cost_markov p B _ hcost) ?_
        refine ENNReal.div_le_of_le_mul ?_
        have h10 : (10 : ℝ≥0∞)⁻¹ * ((B + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((B + 1) / 10) := by
          rw [ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv, mul_comm]
          congr 1
          · rw [← ENNReal.ofReal_natCast]; push_cast; rfl
          · norm_num
        rw [h10]
        refine ENNReal.ofReal_le_ofReal ?_
        have := Nat.le_ceil (10 * E)
        rw [← hB] at this
        linarith
      refine le_trans ?_ (le_trans (add_le_add h2 h3) ?_)
      · unfold Ex
        rw [← ENNReal.tsum_add]
        refine ENNReal.tsum_le_tsum fun x => ?_
        rw [← mul_add]
        refine mul_le_mul' le_rfl ?_
        cases h : x.1 <;> simp
      have e : ∀ a : ℕ, a ≠ 0 → (a : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((a : ℝ)⁻¹) := by
        intro a ha
        rw [ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_natCast]
      have e1 := e 256 (by norm_num)
      have e2 := e 10 (by norm_num)
      have e3 := e 3 (by norm_num)
      push_cast at e1 e2 e3
      rw [e1, e2, e3, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by norm_num)
    have h2 : Tri ans qc (thm4Prog V c k) (fun o _ => ∃ st, o = some st ∧ ScanGood G k st) 3⁻¹ := by
      refine Det.bind_tri (askAll_det O) fun a m ⟨he, _⟩ => ?_
      subst he
      exact hgood
    refine out_le (h2.mono (post' := fun o _ => ∃ st, o = some st ∧ ScanGood G k st ∧
      Forests G st.Fs k ∧ Cert G (Un st.Fs k) k) (fun o _ ⟨st, e, hg⟩ => ?_) le_rfl) le_rfl
    have hF : Forests G st.Fs k := by
      rw [hg.eq]; exact sF_forests G st.pos k hg.1 hg.2.1
    exact ⟨st, e, hg, hF, hF.cert⟩

/-! ## Stages: Theorem 5 and Corollary 6 -/

theorem scan_err' (n : ℕ) (hn : 2 ≤ n) :
    ((n * n : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ell n ≤ ENNReal.ofReal (1 / (256 * n ^ 2)) := by
  have h1 : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by norm_num) n
  have h2 : 256 * n ^ 4 ≤ 2 ^ ell n := by
    unfold ell
    rw [pow_add, mul_comm 4, pow_mul, mul_comm]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left h1 4) (by norm_num)
  have e : ((n * n : ℕ) : ℝ≥0∞) * (2⁻¹) ^ ell n = ENNReal.ofReal ((n * n : ℕ) * (1 / 2) ^ ell n) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, ENNReal.ofReal_pow (by norm_num),
      one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [e]
  refine ENNReal.ofReal_le_ofReal ?_
  have h3 : (256 : ℝ) * n ^ 4 ≤ 2 ^ ell n := by exact_mod_cast h2
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  rw [div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  push_cast
  nlinarith

/-- One attempt: the scan, cut off at twice its expected number of queries. -/
noncomputable def attempt (c : ℕ) (dg : V → ℕ) (k : ℕ) : Prog (Qr V) Rs (Option (ScanSt V)) :=
  trunc qc ⌈2 * scanE c (ell (Fintype.card V)) k dg⌉₊
    (scan k dg (ell (Fintype.card V)) (Fintype.card V) (scan0 V))

/-- Up to `a` attempts. -/
noncomputable def retry (c : ℕ) (dg : V → ℕ) (k : ℕ) : ℕ → Prog (Qr V) Rs (Option (ScanSt V))
  | 0 => Prog.pure none
  | a + 1 => (attempt c dg k).bind fun o =>
      match o with
      | some st => Prog.pure (some st)
      | none => retry c dg k a

/-- The number of attempts of stage `j`. -/
def att (j : ℕ) : ℕ := Nat.clog 2 (10 * (j + 1) ^ 2) + 1

/-- Stages `j, j+1, …` with `k = 2^j`, until the value of the union is below `k`. -/
noncomputable def stages (val : SimpleGraph V → ℕ) (c : ℕ) (dg : V → ℕ) :
    ℕ → ℕ → Prog (Qr V) Rs (Option (SimpleGraph V))
  | 0, _ => Prog.pure none
  | f + 1, j => (retry c dg (2 ^ j) (att j)).bind fun o =>
      match o with
      | some st =>
          if val (Un st.Fs (2 ^ j)) < 2 ^ j then Prog.pure (some (Un st.Fs (2 ^ j)))
          else stages val c dg f (j + 1)
      | none => Prog.pure none

noncomputable def stageProg (val : SimpleGraph V → ℕ) (c : ℕ) :
    Prog (Qr V) Rs (Option (SimpleGraph V)) :=
  (askDeg Finset.univ.toList fun _ => 0).bind fun dg =>
    stages val c dg (Nat.clog 2 (Fintype.card V) + 1) 0

/-- The queries of one attempt of stage `j`. -/
noncomputable def attB (c k : ℕ) (arr : V → List V) : ℕ :=
  ⌈2 * scanE c (ell (Fintype.card V)) k (fun v => (arr v).length)⌉₊

theorem retry_tri (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V) (k : ℕ) :
    ∀ a, Tri ans qc (retry c (fun v => (arr v).length) k a)
      (fun o n => (∃ st, o = some st ∧ ScanGood G k st) ∧ n ≤ a * attB c k arr)
      (2 * ENNReal.ofReal (1 / (256 * Fintype.card V ^ 2)) + 2⁻¹ ^ a) := by
  set dg := fun v => (arr v).length with hdg
  set ℓ := ell (Fintype.card V) with hℓ
  set p := scan k dg ℓ (Fintype.card V) (scan0 V) with hp
  set B := attB c k arr with hB
  obtain ⟨htri, hcost⟩ := scan_run_spec (c := c) O hL k ℓ (by rw [hℓ]; unfold ell; omega)
  have hE0 : 0 ≤ scanE c ℓ k dg := scanE_nonneg _ _ _ _
  have hbad : Ex ans qc (trunc qc B p)
      (fun o _ => o.elim 0 (fun st => if ScanGood G k st then 0 else 1))
      ≤ ENNReal.ofReal (1 / (256 * Fintype.card V ^ 2)) :=
    le_trans (Ex_trunc_some (ans := ans) (cost := qc) p B
      (fun st _ => if ScanGood G k st then 0 else 1)) (le_trans htri (scan_err' _ hn))
  have hcut : Ex ans qc (trunc qc B p) (fun o _ => if o = none then 1 else 0) ≤ 2⁻¹ := by
    refine le_trans (Ex_trunc_none p B) (le_trans (Ex_cost_markov p B _ hcost) ?_)
    refine ENNReal.div_le_of_le_mul ?_
    have h2 : (2 : ℝ≥0∞)⁻¹ * ((B + 1 : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((B + 1) / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), div_eq_mul_inv, mul_comm]
      congr 1
      · rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      · norm_num
    rw [h2]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : 2 * scanE c ℓ k dg ≤ B := Nat.le_ceil _
    linarith
  intro a
  induction a with
  | zero =>
    rw [pow_zero]
    exact le_trans (Ex_ind_le_one _ _ _ _) le_add_self
  | succ a ih =>
    set e := ENNReal.ofReal (1 / (256 * Fintype.card V ^ 2)) with he
    set q := 2 * e + 2⁻¹ ^ a with hq
    unfold Tri at ih ⊢
    rw [retry, Ex_bind]
    refine le_trans (Ex_mono_on ans qc _ (g' := fun o _ =>
      o.elim 0 (fun st => if ScanGood G k st then 0 else 1) + q * (if o = none then 1 else 0))
      fun x hx => ?_) ?_
    · have hx2 : x.2 ≤ B := cost_le_of_mem_support ans qc (trunc_costLE (cost := qc) p B) x hx
      have hmul : B ≤ (a + 1) * B := Nat.le_mul_of_pos_left _ (by omega)
      obtain ⟨o, n⟩ := x
      simp only at hx2 ⊢
      cases o with
      | some st =>
        rw [Ex_pure]
        by_cases h : ScanGood G k st
        · rw [if_pos ⟨⟨st, rfl, h⟩, by omega⟩]; exact zero_le
        · rw [if_neg (fun x => h (by obtain ⟨⟨_, e, g⟩, _⟩ := x; cases e; exact g))]
          simp [h]
      | none =>
        simp only [Option.elim_none, if_true, zero_add, mul_one]
        refine le_trans (Ex_mono_supp _ _ _ fun b m => ?_) ih
        by_cases h : (∃ st, b = some st ∧ ScanGood G k st) ∧ m ≤ a * B
        · rw [if_pos h, if_pos ⟨h.1, by rw [add_mul, one_mul]; omega⟩]
        · rw [if_neg h]; split_ifs <;> simp
    · have hsplit : Ex ans qc (attempt c dg k) (fun o _ =>
            o.elim 0 (fun st => if ScanGood G k st then 0 else 1) + q * (if o = none then 1 else 0))
          = Ex ans qc (trunc qc B p) (fun o _ => o.elim 0 (fun st => if ScanGood G k st then 0 else 1))
            + q * Ex ans qc (trunc qc B p) (fun o _ => if o = none then 1 else 0) := by
        have : attempt c dg k = trunc qc B p := rfl
        rw [this]
        unfold Ex
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
        exact tsum_congr fun x => by ring
      rw [hsplit]
      refine le_trans (add_le_add hbad (mul_le_mul' le_rfl hcut)) (le_of_eq ?_)
      rw [hq, add_mul, pow_succ, ← add_assoc]
      congr 1
      rw [mul_comm 2, mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), mul_one, mul_two]

/-- The failure probability of stage `j`. -/
noncomputable def stErr (n j : ℕ) : ℝ≥0∞ := 2 * ENNReal.ofReal (1 / (256 * n ^ 2)) + 2⁻¹ ^ att j

theorem stages_tri (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V)
    (val : SimpleGraph V → ℕ) (v J : ℕ)
    (hval : ∀ k st, ScanGood G k st → min k v ≤ val (Un st.Fs k) ∧ val (Un st.Fs k) ≤ v)
    (hJ : v < 2 ^ J) :
    ∀ f j, j ≤ J → J < j + f →
      Tri ans qc (stages val c (fun v => (arr v).length) f j)
        (fun o n => (∃ H, o = some H ∧ val H = v ∧ ∃ k st, ScanGood G k st ∧ H = Un st.Fs k ∧ val H < k) ∧
          n ≤ ∑ i ∈ Finset.Icc j J, att i * attB c (2 ^ i) arr)
        (∑ i ∈ Finset.Icc j J, stErr (Fintype.card V) i) := by
  intro f
  induction f with
  | zero => intro j h1 h2; omega
  | succ f ih =>
    intro j hj hf
    have hsum : ∀ {M : Type} [AddCommMonoid M] (g : ℕ → M),
        ∑ i ∈ Finset.Icc j J, g i = g j + ∑ i ∈ Finset.Icc (j + 1) J, g i := by
      intro M _ g
      rw [← Finset.insert_Icc_add_one_left_eq_Icc hj, Finset.sum_insert (by simp)]
    rw [stages, hsum (stErr (Fintype.card V))]
    refine Tri.bind (retry_tri O hL hn (2 ^ j) (att j)) ?_
    rintro o n ⟨⟨st, rfl, hg⟩, hcost⟩
    simp only
    obtain ⟨hlo, hhi⟩ := hval _ _ hg
    split_ifs with hstop
    · refine Tri.pure ⟨⟨_, rfl, by omega, _, st, hg, rfl, hstop⟩, ?_⟩ _
      rw [hsum (fun i => att i * attB c (2 ^ i) arr)]
      omega
    · have hjJ : j < J := by
        refine lt_of_le_of_ne hj fun e => hstop ?_
        subst e; omega
      refine (ih (j + 1) hjJ (by omega)).mono (fun o m ⟨h1, h2⟩ => ⟨h1, ?_⟩) le_rfl
      rw [hsum (fun i => att i * attB c (2 ^ i) arr)]
      omega

theorem sum_inv_sq (N : ℕ) :
    (∑ i ∈ Finset.range (N + 1), (1 : ℝ) / ((i : ℝ) + 1) ^ 2) ≤ 2 - 1 / ((N : ℝ) + 1) := by
  induction N with
  | zero => simp; norm_num
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have h : (1 : ℝ) / ((N + 1 : ℕ) + 1) ^ 2 ≤ 1 / (N + 1) - 1 / ((N + 1 : ℕ) + 1) := by
      have e : (1 : ℝ) / (N + 1) - 1 / ((N + 1 : ℕ) + 1) = 1 / ((N + 1) * (N + 2)) := by
        push_cast; field_simp; ring
      rw [e]
      refine one_div_le_one_div_of_le (by positivity) ?_
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) N]
    linarith

theorem stErr_sum (n J : ℕ) (hn : 2 ≤ n) (hJ : J ≤ n) :
    ∑ i ∈ Finset.Icc 0 J, stErr n i ≤ 3⁻¹ := by
  have h1 : ∀ i, stErr n i ≤ ENNReal.ofReal (2 / (256 * n ^ 2) + 1 / 20 * (1 / (i + 1) ^ 2)) := by
    intro i
    unfold stErr
    have h2 : 10 * (i + 1) ^ 2 ≤ 2 ^ Nat.clog 2 (10 * (i + 1) ^ 2) := Nat.le_pow_clog (by norm_num) _
    have h3 : ((2 : ℝ≥0∞)⁻¹) ^ att i = ENNReal.ofReal ((1 / 2) ^ att i) := by
      rw [ENNReal.ofReal_pow (by norm_num), one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]
      norm_num
    have h4 : (2 : ℝ≥0∞) * ENNReal.ofReal (1 / (256 * n ^ 2)) = ENNReal.ofReal (2 / (256 * n ^ 2)) := by
      rw [show (2 : ℝ) / (256 * n ^ 2) = 2 * (1 / (256 * n ^ 2)) by ring,
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    rw [h3, h4, ← ENNReal.ofReal_add (by positivity) (by positivity)]
    refine ENNReal.ofReal_le_ofReal (add_le_add le_rfl ?_)
    have h5 : (20 : ℝ) * (i + 1) ^ 2 ≤ 2 ^ att i := by
      unfold att
      rw [pow_succ (2 : ℝ)]
      have : (10 : ℝ) * (i + 1) ^ 2 ≤ 2 ^ Nat.clog 2 (10 * (i + 1) ^ 2) := by exact_mod_cast h2
      linarith
    rw [div_pow, one_pow, show (1 : ℝ) / 20 * (1 / ((i : ℝ) + 1) ^ 2) = 1 / (20 * ((i : ℝ) + 1) ^ 2) by
      rw [div_mul_div_comm, one_mul]]
    exact one_div_le_one_div_of_le (by positivity) h5
  refine le_trans (Finset.sum_le_sum fun i _ => h1 i) ?_
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    show (3 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 3) by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; norm_num]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, ← Finset.mul_sum, nsmul_eq_mul]
  have h6 : Finset.Icc 0 J = Finset.range (J + 1) := by
    ext x; simp
  rw [h6]
  have h7 := sum_inv_sq J
  have h8 : (0 : ℝ) ≤ 1 / (J + 1) := by positivity
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have h9 : ((J + 1 - 0 : ℕ) : ℝ) * (2 / (256 * n ^ 2)) ≤ 1 / 100 := by
    have : ((J + 1 - 0 : ℕ) : ℝ) ≤ n + 1 := by
      rw [Nat.sub_zero]; exact_mod_cast Nat.add_le_add_right hJ 1
    refine le_trans (mul_le_mul_of_nonneg_right this (by positivity)) ?_
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- The query bound of Theorem 5, for the value `v`:
`n + a ((72 c ⌈log₂ n⌉ √(mn) + 1) (J + 1) + 32 c √(mn(v+1)))` with `J = ⌈log₂ (v+1)⌉` stages and
`a = ⌈log₂ (10 (J+1)²)⌉ + 1` attempts per stage. -/
noncomputable def stageB (c n m v : ℕ) : ℝ :=
  n + att (Nat.clog 2 (v + 1)) *
    ((72 * c * Nat.clog 2 n * Real.sqrt (m * n) + 1) * (Nat.clog 2 (v + 1) + 1)
      + 36 * c * Real.sqrt (m * n * (v + 1)))

theorem sum_sqrt_two (J : ℕ) :
    ∑ i ∈ Finset.range (J + 1), Real.sqrt (2 ^ i) ≤ 4 * Real.sqrt (2 ^ J) - 3 := by
  induction J with
  | zero => norm_num
  | succ J ih =>
    rw [Finset.sum_range_succ]
    have e : Real.sqrt (2 ^ (J + 1)) = Real.sqrt 2 * Real.sqrt (2 ^ J) := by
      rw [← Real.sqrt_mul (by norm_num), pow_succ']
    have h2 : 4 / 3 ≤ Real.sqrt 2 := by
      apply Real.le_sqrt_of_sq_le; norm_num
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg ((2 : ℝ) ^ J))]

theorem two_pow_clog_le (v : ℕ) : 2 ^ Nat.clog 2 (v + 1) ≤ 2 * (v + 1) := by
  rcases Nat.eq_zero_or_pos v with rfl | hv
  · simp
  have h := Nat.pow_pred_clog_lt_self (by norm_num : 1 < 2) (show 1 < v + 1 by omega)
  have hpos : 0 < Nat.clog 2 (v + 1) := Nat.clog_pos (by norm_num) (by omega)
  have e : 2 ^ Nat.clog 2 (v + 1) = 2 * 2 ^ (Nat.clog 2 (v + 1)).pred := by
    rw [← pow_succ', Nat.pred_eq_sub_one]
    congr 1; omega
  omega

theorem att_mono {i j : ℕ} (h : i ≤ j) : att i ≤ att j := by
  unfold att
  exact Nat.add_le_add_right (Nat.clog_mono_right 2
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))) _

/-- The queries of the stages up to `J = ⌈log₂ (v+1)⌉`. -/
theorem stage_arith (hL : Lists G arr) (hn : 2 ≤ Fintype.card V) (v : ℕ) :
    (Fintype.card V : ℝ) + (∑ i ∈ Finset.Icc 0 (Nat.clog 2 (v + 1)), att i * attB c (2 ^ i) arr : ℕ)
      ≤ stageB c (Fintype.card V) G.edgeFinset.card v := by
  set n := Fintype.card V with hn'
  set m := G.edgeFinset.card with hm
  set J := Nat.clog 2 (v + 1) with hJ
  set A := 72 * (c : ℝ) * Nat.clog 2 n * Real.sqrt (m * n) + 1 with hA
  have hone : ∀ i ∈ Finset.Icc 0 J, ((att i * attB c (2 ^ i) arr : ℕ) : ℝ)
      ≤ att J * (A + 6 * c * Real.sqrt (m * n) * Real.sqrt (2 ^ i)) := by
    intro i hi
    have h1 : (att i : ℝ) ≤ att J := by exact_mod_cast att_mono (Finset.mem_Icc.1 hi).2
    have h2 : (attB c (2 ^ i) arr : ℝ) ≤ A + 6 * c * Real.sqrt (m * n) * Real.sqrt (2 ^ i) := by
      have h3 := scanE_le hL hn c (2 ^ i)
      rw [← hn', ← hm] at h3
      have h4 : Real.sqrt (m * n * (2 ^ i : ℕ)) = Real.sqrt (m * n) * Real.sqrt (2 ^ i) := by
        rw [← Real.sqrt_mul (by positivity)]; push_cast; rfl
      rw [h4] at h3
      have h5 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 * scanE c (ell n) (2 ^ i)
        (fun v => (arr v).length) by
        have := scanE_nonneg c (ell n) (2 ^ i) (fun v => (arr v).length); linarith)
      unfold attB
      rw [← hn']
      refine le_trans h5.le ?_
      rw [hA]; linarith
    push_cast
    exact mul_le_mul h1 h2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hs : ∑ i ∈ Finset.Icc 0 J, Real.sqrt (2 ^ i) ≤ 6 * Real.sqrt (v + 1) := by
    have h6 : Finset.Icc 0 J = Finset.range (J + 1) := by ext x; simp
    rw [h6]
    have h7 := sum_sqrt_two J
    have h8 : Real.sqrt (2 ^ J) ≤ 3 / 2 * Real.sqrt (v + 1) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
      have : (2 : ℝ) ^ J ≤ 2 * (v + 1) := by exact_mod_cast two_pow_clog_le v
      nlinarith [Nat.cast_nonneg (α := ℝ) v]
    linarith
  have htot : ((∑ i ∈ Finset.Icc 0 J, att i * attB c (2 ^ i) arr : ℕ) : ℝ)
      ≤ att J * (A * (J + 1) + 36 * c * Real.sqrt (m * n * (v + 1))) := by
    rw [Nat.cast_sum]
    refine le_trans (Finset.sum_le_sum hone) ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, ← Finset.mul_sum,
      nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h9 := mul_le_mul_of_nonneg_left hs (show (0 : ℝ) ≤ 6 * c * Real.sqrt (m * n) by positivity)
    have h10 : Real.sqrt (m * n * (v + 1)) = Real.sqrt (m * n) * Real.sqrt (v + 1) :=
      Real.sqrt_mul (by positivity) _
    rw [h10]
    push_cast
    linarith
  unfold stageB
  rw [← hJ, ← hA]
  linarith

theorem stageB_mono (c n : ℕ) {m m' v v' : ℕ} (hm : m ≤ m') (hv : v ≤ v') :
    stageB c n m v ≤ stageB c n m' v' := by
  unfold stageB
  have h1 : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have h2 : (v : ℝ) ≤ v' := by exact_mod_cast hv
  have h3 : Nat.clog 2 (v + 1) ≤ Nat.clog 2 (v' + 1) := Nat.clog_mono_right 2 (by omega)
  have h4 : (att (Nat.clog 2 (v + 1)) : ℝ) ≤ att (Nat.clog 2 (v' + 1)) := by
    exact_mod_cast att_mono h3
  have h5 : (Nat.clog 2 (v + 1) : ℝ) ≤ Nat.clog 2 (v' + 1) := by exact_mod_cast h3
  gcongr

/-- The stage program, cut off at the bound for `m = n²` and value `n`. -/
noncomputable def stageCut (val : SimpleGraph V → ℕ) (c : ℕ) :
    Prog (Qr V) Rs (Option (Option (SimpleGraph V))) :=
  trunc qc ⌈stageB c (Fintype.card V) (Fintype.card V ^ 2) (Fintype.card V)⌉₊ (stageProg val c)

/-- **The doubling search.** For a value that every correct scan with cap `k` approximates from below up to `k`,
the stages find it with probability at least `2/3` within `stageB` queries. -/
theorem stage_spec (O : Oracle c arr ans) (hL : Lists G arr) (hn : 2 ≤ Fintype.card V)
    (val : SimpleGraph V → ℕ) (v : ℕ) (hv : v < Fintype.card V)
    (hval : ∀ k st, ScanGood G k st → min k v ≤ val (Un st.Fs k) ∧ val (Un st.Fs k) ≤ v) :
    Tri ans qc (stageCut val c)
      (fun o n => ∃ H, o = some (some H) ∧ val H = v ∧
        (∃ k st, ScanGood G k st ∧ H = Un st.Fs k ∧ val H < k) ∧
        (n : ℝ) ≤ stageB c (Fintype.card V) G.edgeFinset.card v) 3⁻¹ := by
  set J := Nat.clog 2 (v + 1) with hJ
  have hJv : v < 2 ^ J := lt_of_lt_of_le (Nat.lt_succ_self v) (Nat.le_pow_clog (by norm_num) _)
  have hJn : J ≤ Nat.clog 2 (Fintype.card V) := Nat.clog_mono_right 2 (by omega)
  have hJn' : J ≤ Fintype.card V := by
    refine le_trans hJn (Nat.clog_le_of_le_pow ?_)
    exact (Nat.lt_two_pow_self).le
  have hm : G.edgeFinset.card ≤ Fintype.card V ^ 2 := by
    refine le_trans G.card_edgeFinset_le_card_choose_two ?_
    rw [Nat.choose_two_right, sq]
    exact le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  have h : Tri ans qc (stageProg val c)
      (fun o n => (∃ H, o = some H ∧ val H = v ∧ ∃ k st, ScanGood G k st ∧ H = Un st.Fs k ∧ val H < k) ∧
        (n : ℝ) ≤ stageB c (Fintype.card V) G.edgeFinset.card v) 3⁻¹ := by
    unfold stageProg
    refine Det.bind_tri (askAll_det O) fun dg n0 ⟨hdg, hn0⟩ => ?_
    subst hdg
    refine (stages_tri O hL hn val v J hval hJv _ 0 (Nat.zero_le _) (by omega)).mono
      (fun o m ⟨h1, h2⟩ => ⟨h1, ?_⟩) (stErr_sum _ _ hn hJn')
    have h3 := stage_arith (c := c) hL hn v
    rw [← hJ] at h3
    have h4 : ((m + n0 : ℕ) : ℝ) ≤ Fintype.card V
        + (∑ i ∈ Finset.Icc 0 J, att i * attB c (2 ^ i) arr : ℕ) := by
      rw [hn0, add_comm]
      exact_mod_cast Nat.add_le_add_left h2 _
    exact le_trans h4 h3
  have h' : Tri ans qc (stageProg val c)
      (fun o n => ((∃ H, o = some H ∧ val H = v ∧ ∃ k st, ScanGood G k st ∧ H = Un st.Fs k ∧ val H < k) ∧
        (n : ℝ) ≤ stageB c (Fintype.card V) G.edgeFinset.card v) ∧
        n ≤ ⌈stageB c (Fintype.card V) (Fintype.card V ^ 2) (Fintype.card V)⌉₊) 3⁻¹ := by
    refine h.mono (fun o n ⟨h1, h2⟩ => ⟨⟨h1, h2⟩, ?_⟩) le_rfl
    have := le_trans h2 (stageB_mono c (Fintype.card V) hm hv.le)
    exact_mod_cast le_trans this (Nat.le_ceil _)
  refine (Tri.trunc h').mono (fun o n ⟨a, e, ⟨H, ea, h1, h2⟩, h3⟩ => ?_) le_rfl
  exact ⟨H, by rw [e, ea], h1, h2, h3⟩

/-! ## Theorem 5 and Corollary 6 -/

/-- The program of Theorem 5. -/
noncomputable def thm5Prog (c : ℕ) (s t : V) :
    Prog (Qr V) Rs (Option (ℕ × Finset V × (V → V → ℤ))) :=
  (stageCut (lamST s t) c).bind fun o =>
    Prog.pure (o.join.map fun H => (lamST s t H, bestCut (cutsST s t) H, maxFlow H s t))

/-- **Theorem 5.** Given the max-flow min-cut theorem: with probability at least `2/3` the program returns
`f = λ_st`, a minimum `s`-`t` cut and a maximum `s`-`t` flow, and makes at most `stageB c n m f` queries, that is
`n + O((√(mn(f+1)) + (√(mn) log n + 1) log(f+2)) log log(f+4))`; every run makes at most `⌈stageB c n n² n⌉` queries.
The program does not know `f`. -/
theorem theorem5 (hmf : MaxFlowMinCut V) (O : Oracle c arr ans) (hL : Lists G arr) (s t : V)
    (hst : s ≠ t) :
    CostLE qc (thm5Prog c s t)
      ⌈stageB c (Fintype.card V) (Fintype.card V ^ 2) (Fintype.card V)⌉₊ ∧
    (eval ans qc (thm5Prog c s t)).toOuterMeasure
      {x | ¬ ∃ out, x.1 = some out ∧ STGood G s t out ∧
        (x.2 : ℝ) ≤ stageB c (Fintype.card V) G.edgeFinset.card (lamST s t G)} ≤ 3⁻¹ := by
  refine ⟨costLE_bind_pure (trunc_costLE _ _), ?_⟩
  have hn : 2 ≤ Fintype.card V := Fintype.one_lt_card_iff.2 ⟨s, t, hst⟩
  obtain ⟨hS, hv⟩ := lamST_cuts hst G
  have hcert : ∀ k st, ScanGood G k st → Cert G (Un st.Fs k) k := by
    intro k st hg
    have hF : Forests G st.Fs k := by rw [hg.eq]; exact sF_forests G st.pos k hg.1 hg.2.1
    exact hF.cert
  have h := stage_spec (c := c) O hL hn (lamST s t) (lamST s t G) hv
    (fun k st hg => (hcert k st hg).val hS)
  refine out_le (p := thm5Prog c s t) (post := fun o n => ∃ out, o = some out ∧ STGood G s t out ∧
    (n : ℝ) ≤ stageB c (Fintype.card V) G.edgeFinset.card (lamST s t G))
    (Tri.map h fun o n ⟨H, e, _, ⟨k, st, hg, hH, hlt⟩, hb⟩ => ?_) le_rfl
  have hc : Cert G H k := by rw [hH]; exact hcert k st hg
  exact ⟨_, by rw [e]; rfl, stGood_of_cert hmf hst hc hlt, hb⟩

/-- The program of Corollary 6 that decides `k`-vertex-connectivity. -/
noncomputable def cor6DecProg (V : Type) [Fintype V] [DecidableEq V] (c k : ℕ) :
    Prog (Qr V) Rs (Option Bool) :=
  (thm4Prog V c k).bind fun o => Prog.pure (o.map fun st => decide (k ≤ kappa (Un st.Fs k)))

theorem costsupp_bind_pure {α β : Type} {p : Prog (Qr V) Rs α} {f : α → β}
    {P : ℕ → Prop} (h : ∀ x ∈ (eval ans qc p).support, P x.2) :
    ∀ x ∈ (eval ans qc (p.bind fun a => Prog.pure (f a))).support, P x.2 := by
  intro x hx
  by_contra hP
  have h0 : Ex ans qc (p.bind fun a => Prog.pure (f a)) (fun _ n => if P n then 0 else 1) = 0 := by
    rw [Ex_bind]
    simp only [Ex_pure, zero_add]
    rw [← nonpos_iff_eq_zero]
    refine le_trans (Ex_mono_on _ _ _ (g' := fun _ _ => 0) fun y hy => ?_) (by simp [Ex])
    rw [if_pos (h y hy)]
  unfold Ex at h0
  rw [ENNReal.tsum_eq_zero] at h0
  have := (mul_eq_zero.1 (h0 x)).resolve_left hx
  change (if P x.2 then (0 : ℝ≥0∞) else 1) = 0 at this
  rw [if_neg hP] at this
  exact one_ne_zero this

/-- **Corollary 6, decision.** Given [11]: with probability at least `2/3` the program decides whether `G` is
`k`-vertex-connected; every run makes at most `n + 360 c ⌈log₂ n⌉ √(mn) + 30 c √(mnk) + 1` queries. -/
theorem corollary6_decide (h11 : CKT V) (O : Oracle c arr ans) (hL : Lists G arr)
    (hn : 2 ≤ Fintype.card V) (k : ℕ) :
    (∀ x ∈ (eval ans qc (cor6DecProg V c k)).support, (x.2 : ℝ) ≤ Fintype.card V
      + 360 * c * Nat.clog 2 (Fintype.card V) * Real.sqrt (G.edgeFinset.card * Fintype.card V)
      + 30 * c * Real.sqrt (G.edgeFinset.card * Fintype.card V * k) + 1) ∧
    (eval ans qc (cor6DecProg V c k)).toOuterMeasure
      {x | x.1 ≠ some (decide (k ≤ kappa G))} ≤ 3⁻¹ := by
  obtain ⟨h1, h2⟩ := theorem4 O hL hn k
  refine ⟨costsupp_bind_pure (P := fun m => (m : ℝ) ≤ Fintype.card V
      + 360 * c * Nat.clog 2 (Fintype.card V) * Real.sqrt (G.edgeFinset.card * Fintype.card V)
      + 30 * c * Real.sqrt (G.edgeFinset.card * Fintype.card V * k) + 1) h1, ?_⟩
  have h3 : Tri ans qc (thm4Prog V c k)
      (fun o _ => ∃ st, o = some st ∧ ScanGood G k st ∧ Forests G st.Fs k ∧ Cert G (Un st.Fs k) k)
      3⁻¹ := by
    refine le_trans (le_of_eq ?_) h2
    rw [PMF.toOuterMeasure_apply]
    refine tsum_congr fun x => ?_
    dsimp only
    by_cases hx : ∃ st, x.1 = some st ∧ ScanGood G k st ∧ Forests G st.Fs k ∧ Cert G (Un st.Fs k) k
    · rw [if_pos hx, Set.indicator_apply, if_neg (by exact not_not_intro hx), mul_zero]
    · rw [if_neg hx, Set.indicator_apply, if_pos (by exact hx), mul_one]
  refine out_le (p := cor6DecProg V c k) (post := fun o _ => o = some (decide (k ≤ kappa G)))
    (Tri.map h3 fun o n ⟨st, e, hg, _, _⟩ => ?_) le_rfl
  have hv := kappa_cert h11 G st.pos k hg.1 hg.2.1
  rw [← hg.eq] at hv
  rw [e]
  simp only [Option.map_some]
  refine congrArg some (decide_eq_decide.2 ?_)
  rcases le_total k (kappa G) with h | h
  · rw [min_eq_left h] at hv; omega
  · rw [min_eq_right h] at hv; omega

/-- The program of Corollary 6 that computes `κ`. -/
noncomputable def cor6Prog (V : Type) [Fintype V] [DecidableEq V] (c : ℕ) :
    Prog (Qr V) Rs (Option ℕ) :=
  (stageCut (V := V) kappa c).bind fun o => Prog.pure (o.join.map kappa)

/-- **Corollary 6, value.** Given [11]: with probability at least `2/3` the program returns `κ` and makes at most
`stageB c n m κ` queries; every run makes at most `⌈stageB c n n² n⌉` queries. The program does not know `κ`. -/
theorem corollary6_value (h11 : CKT V) (O : Oracle c arr ans) (hL : Lists G arr)
    (hn : 2 ≤ Fintype.card V) :
    CostLE qc (cor6Prog V c)
      ⌈stageB c (Fintype.card V) (Fintype.card V ^ 2) (Fintype.card V)⌉₊ ∧
    (eval ans qc (cor6Prog V c)).toOuterMeasure
      {x | ¬ (x.1 = some (kappa G) ∧
        (x.2 : ℝ) ≤ stageB c (Fintype.card V) G.edgeFinset.card (kappa G))} ≤ 3⁻¹ := by
  refine ⟨costLE_bind_pure (trunc_costLE _ _), ?_⟩
  have : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  have h := stage_spec (c := c) O hL hn kappa (kappa G) (kappa_lt G) (fun k st hg => by
    have hv := kappa_cert h11 G st.pos k hg.1 hg.2.1
    rwa [← hg.eq] at hv)
  refine out_le (p := cor6Prog V c) (post := fun o n => o = some (kappa G) ∧
    (n : ℝ) ≤ stageB c (Fintype.card V) G.edgeFinset.card (kappa G))
    (Tri.map h fun o n ⟨H, e, h1, _, hb⟩ => ?_) le_rfl
  exact ⟨by rw [e]; simp [Option.join, h1], hb⟩

end

end SmallCut
