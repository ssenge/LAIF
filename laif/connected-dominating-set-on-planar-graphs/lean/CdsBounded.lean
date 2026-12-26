import Mathlib
import CdsUniform

/-!
# Theorem 5 without knowledge of the vertex set

The vertices know a number `N` that bounds the identifiers, and nothing else about the network. An
algorithm is an `Algorithm (Fin N) (Option I) σ B`, fixed before the network: `Fin N` is the space
of identifiers. A network is a graph `G` on any finite type `V` with an embedding `e : V ↪ Fin N`,
the identifiers. It runs as the graph `net e G` on `Fin N`, in which the identifiers that do not
occur are isolated vertices with input `none`. They exchange no message with the network, and the
vertices of the network do not know which identifiers occur.

* `walk_lift`, `wreach_card`: walks and weak reachability sets of `net e G` come from `G`.
* `sC_em`: the connection step commutes with the embedding.
* `bounded_total`: the composed algorithm on `net e G` gives a connected dominating set of `G`.
* `cds_theorem5_twelve_bounded`, `cds_theorem5_two_bounded`: Theorem 5 in this model.
-/

namespace CdsBounded

open SimpleGraph Finset Cslib.Congest CongestTools CdsConnect CdsLocal CdsCongest CdsTabRec
  CdsBcastFull CdsCompose CdsRatio CdsPlanar CdsUniform
open Classical

/-! ## Networks on the space of identifiers -/

section Model

variable {V W I : Type}

/-- The network as a graph on the space `W` of identifiers. -/
def net (e : V ↪ W) (G : SimpleGraph V) : SimpleGraph W := G.map e

theorem net_adj {e : V ↪ W} {G : SimpleGraph V} {a b : W} :
    (net e G).Adj a b ↔ ∃ u v, G.Adj u v ∧ e u = a ∧ e v = b := by
  unfold net; exact SimpleGraph.map_adj _ _ _ _

theorem net_adj_e {e : V ↪ W} {G : SimpleGraph V} {u v : V} :
    (net e G).Adj (e u) (e v) ↔ G.Adj u v := by
  rw [net_adj]
  constructor
  · rintro ⟨u', v', h, hu, hv⟩
    rwa [← e.injective hu, ← e.injective hv]
  · intro h; exact ⟨u, v, h, rfl, rfl⟩

/-- The inputs: `none` at the identifiers that do not occur. -/
noncomputable def inpE (e : V ↪ W) (inp : V → I) : W → Option I :=
  Function.extend e (fun v => some (inp v)) (fun _ => none)

theorem inpE_e (e : V ↪ W) (inp : V → I) (v : V) : inpE e inp (e v) = some (inp v) :=
  e.injective.extend_apply _ _ v

theorem inpE_off (e : V ↪ W) (inp : V → I) {w : W} (h : ¬ ∃ v, e v = w) : inpE e inp w = none :=
  Function.extend_apply' _ _ _ h

/-- The vertices of the network that output `true` after `t` rounds. -/
noncomputable def outB [Fintype V] {σ : Type} {B : ℕ} (A : Algorithm W (Option I) σ B)
    (e : V ↪ W) (G : SimpleGraph V) (inp : V → I) (t : ℕ) : Finset V :=
  Finset.univ.filter (fun v => A.out (e v) (A.run (net e G) (inpE e inp) t (e v)) = true)

/-- The algorithm `A`, with output `true` at the vertices with input `none`. -/
def absent {σ : Type} {B : ℕ} (A : Algorithm W (Option I) σ B) :
    Algorithm W (Option I) (Bool × σ) B where
  init v i := (i.isNone, A.init v i)
  send v s w := A.send v s.2 w
  step v s m := (s.1, A.step v s.2 m)
  out v s := s.1 || A.out v s.2

theorem absent_run {σ : Type} {B : ℕ} (A : Algorithm W (Option I) σ B) (H : SimpleGraph W)
    (inp : W → Option I) : ∀ (t : ℕ) (v : W),
      (absent A).run H inp t v = ((inp v).isNone, A.run H inp t v)
  | 0, _ => rfl
  | t + 1, v => by
    show (absent A).step v ((absent A).run H inp t v) (fun w => if H.Adj w v then
      some ((absent A).send w ((absent A).run H inp t w) v) else none) = _
    simp only [absent_run A H inp t]
    rfl

theorem absent_broadcast {σ : Type} {B : ℕ} {A : Algorithm W (Option I) σ B}
    (h : IsBroadcast A) : IsBroadcast (absent A) := fun v s w w' => h v s.2 w w'

/-- A walk of `net e G` that starts at a vertex of the network comes from a walk of `G`. -/
theorem walk_lift {e : V ↪ W} {G : SimpleGraph V} : ∀ {a b : W} (p : (net e G).Walk a b) {v : V},
    e v = a → ∃ u, e u = b ∧ ∃ q : G.Walk v u, q.length = p.length ∧
      ∀ x ∈ q.support, e x ∈ p.support
  | _, _, .nil, v, h => ⟨v, h, .nil, rfl, by simp [h]⟩
  | _, _, .cons hab p, v, h => by
    obtain ⟨x, y, hxy, hx, hy⟩ := net_adj.1 hab
    obtain rfl : x = v := e.injective (hx.trans h.symm)
    obtain ⟨u, hu, q, hq, hs⟩ := walk_lift p hy
    refine ⟨u, hu, .cons hxy q, by simp [hq], fun z hz => ?_⟩
    rw [Walk.support_cons, List.mem_cons] at hz ⊢
    rcases hz with rfl | hz
    · exact Or.inl h
    · exact Or.inr (hs z hz)

end Model

/-! ## The connection step on the space of identifiers -/

section Step

variable {V W : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype W] [DecidableEq W]
  [Nonempty W]
variable {e : V ↪ W} {G : SimpleGraph V}

/-- A bound on the weak reachability sets of `G` holds for `net e G`. -/
theorem wreach_card {ρ : V → ℕ} {ρ' : W → ℕ} (hρ : ∀ v, ρ' (e v) = ρ v) {k d : ℕ} (hd1 : 1 ≤ d)
    (hd : ∀ v, (Finset.univ.filter (fun m => WReach G ρ k v m)).card ≤ d) (w : W) :
    (Finset.univ.filter (fun m => WReach (net e G) ρ' k w m)).card ≤ d := by
  by_cases hw : ∃ v, e v = w
  · obtain ⟨v, rfl⟩ := hw
    refine le_trans (Finset.card_le_card (t := (Finset.univ.filter
      (fun m => WReach G ρ k v m)).image e) fun m hm => ?_) (Finset.card_image_le.trans (hd v))
    obtain ⟨-, p, hl, hs⟩ := Finset.mem_filter.1 hm
    obtain ⟨u, rfl, q, hq, hqs⟩ := walk_lift p rfl
    refine Finset.mem_image.2 ⟨u, Finset.mem_filter.2 ⟨Finset.mem_univ _, q, by omega,
      fun x hx => ?_⟩, rfl⟩
    have := hs _ (hqs x hx)
    rwa [hρ, hρ] at this
  · refine le_trans (Finset.card_le_card (t := {w}) fun m hm => ?_) (by simpa using hd1)
    obtain ⟨-, p, -, -⟩ := Finset.mem_filter.1 hm
    cases p with
    | nil => exact Finset.mem_singleton_self _
    | cons h _ =>
      obtain ⟨u, _, _, hu, _⟩ := net_adj.1 h
      exact absurd ⟨u, hu⟩ hw

/-- The image of a pair of vertices. -/
def em (e : V ↪ W) (q : V × V) : W × W := (e q.1, e q.2)

variable {T : Finset V} {T' : Finset W} {ctr : V → V} {ctr' : W → W} {id' : W → ℕ}

theorem crossing_em (hc : ∀ v, ctr' (e v) = e (ctr v)) {q : V × V} :
    Crossing (net e G) ctr' (em e q) ↔ Crossing G ctr q := by
  unfold Crossing em
  rw [net_adj_e, hc, hc, Ne, e.injective.eq_iff]

theorem crossing_ex {p : W × W} (h : Crossing (net e G) ctr' p) : ∃ q, p = em e q := by
  obtain ⟨u, v, -, hu, hv⟩ := net_adj.1 h.1
  exact ⟨(u, v), Prod.ext hu.symm hv.symm⟩

theorem cost_em (hT : ∀ v, e v ∈ T' ↔ v ∈ T) (q : V × V) : cost T' (em e q) = cost T q := by
  unfold cost em
  by_cases h1 : q.1 ∈ T <;> by_cases h2 : q.2 ∈ T <;> simp [hT, h1, h2]

theorem key5_em (hT : ∀ v, e v ∈ T' ↔ v ∈ T) (hc : ∀ v, ctr' (e v) = e (ctr v)) (q : V × V) :
    key5 T' ctr' id' (em e q) = key5 T ctr (fun v => id' (e v)) q := by
  unfold key5 tri
  rw [cost_em hT]
  simp only [em, hc]

theorem cwalk_em (hc : ∀ v, ctr' (e v) = e (ctr v)) : ∀ (l : List (V × V)) (a b : V),
    CWalk (net e G) ctr' (e a) (e b) (l.map (em e)) ↔ CWalk G ctr a b l
  | [], _, _ => e.injective.eq_iff
  | q :: l, a, b => by
    show (Crossing (net e G) ctr' (em e q) ∧ ctr' (e q.1) = e a ∧
      CWalk (net e G) ctr' (ctr' (e q.2)) (e b) (l.map (em e))) ↔ _
    rw [crossing_em hc, hc, hc, e.injective.eq_iff, cwalk_em hc l]
    exact Iff.rfl

theorem cwalk_ex : ∀ (l : List (W × W)) {a b : W}, CWalk (net e G) ctr' a b l →
    ∃ m : List (V × V), l = m.map (em e)
  | [], _, _, _ => ⟨[], rfl⟩
  | _ :: l, _, _, ⟨h, _, hw⟩ => by
    obtain ⟨q, rfl⟩ := crossing_ex h
    obtain ⟨m, rfl⟩ := cwalk_ex l hw
    exact ⟨q :: m, rfl⟩

theorem delC_em (hT : ∀ v, e v ∈ T' ↔ v ∈ T) (hc : ∀ v, ctr' (e v) = e (ctr v)) {L : ℕ}
    {q : V × V} :
    DelC (net e G) T' ctr' id' L (em e q) ↔ DelC G T ctr (fun v => id' (e v)) L q := by
  constructor
  · rintro ⟨l, hw, hlen, hk⟩
    obtain ⟨m, rfl⟩ := cwalk_ex l hw
    refine ⟨m, ?_, by simpa using hlen, fun x hx => ?_⟩
    · have hw' : CWalk (net e G) ctr' (ctr' (e q.1)) (ctr' (e q.2)) (m.map (em e)) := hw
      rwa [hc, hc, cwalk_em hc] at hw'
    · have := hk _ (List.mem_map_of_mem hx)
      rwa [key5_em hT hc, key5_em hT hc] at this
  · rintro ⟨m, hw, hlen, hk⟩
    refine ⟨m.map (em e), ?_, by simpa using hlen, fun x hx => ?_⟩
    · show CWalk (net e G) ctr' (ctr' (e q.1)) (ctr' (e q.2)) (m.map (em e))
      rwa [hc, hc, cwalk_em hc]
    · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
      rw [key5_em hT hc, key5_em hT hc]
      exact hk y hy

/-- The connection step commutes with the embedding. -/
theorem sC_em (hT : ∀ v, e v ∈ T' ↔ v ∈ T) (hc : ∀ v, ctr' (e v) = e (ctr v)) {L : ℕ} (v : V) :
    e v ∈ sC (net e G) T' ctr' id' L ↔ v ∈ sC G T ctr (fun v => id' (e v)) L := by
  simp only [sC, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hT]
  apply or_congr Iff.rfl
  constructor
  · rintro ⟨p, hp, hd, hv⟩
    obtain ⟨q, rfl⟩ := crossing_ex hp
    exact ⟨q, (crossing_em hc).1 hp, fun h => hd ((delC_em hT hc).2 h),
      hv.imp (fun h => e.injective h) (fun h => e.injective h)⟩
  · rintro ⟨q, hq, hd, hv⟩
    exact ⟨em e q, (crossing_em hc).2 hq, fun h => hd ((delC_em hT hc).1 h),
      hv.imp (fun h => congrArg e h) (fun h => congrArg e h)⟩

end Step

/-! ## The composed algorithm -/

section Main

variable {W I : Type} [Fintype W] [DecidableEq W] [Nonempty W]

theorem mem_outB {V σ : Type} [Fintype V] {B : ℕ} (A : Algorithm W (Option I) σ B) (e : V ↪ W)
    (G : SimpleGraph V) (inp : V → I) (t : ℕ) (v : V) :
    v ∈ outB A e G inp t ↔ e v ∈ outT A (net e G) (inpE e inp) t := by
  simp only [outB, outT, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The composed algorithm on the space of identifiers: `A₀`, then `A₂`, then the tables. It is
fixed before the network. -/
noncomputable def fullB {σ₀ σ₂ : Type} {B₀ B₂ : ℕ} (A₀ : Algorithm W (Option I) σ₀ B₀) (r₀ : ℕ)
    (A₂ : Algorithm W (Option I) σ₂ B₂) (r₂ : ℕ) (rk₂ : W → σ₂ → ℕ) (id' : W → ℕ) (L R K : ℕ)
    (hK : 0 < K) :=
  full (absent A₀) r₀ A₂ r₂ (fun w s => min (rk₂ w s) R) id' L R K hK

theorem fullB_broadcast {σ₀ σ₂ : Type} {B₀ B₂ : ℕ} (A₀ : Algorithm W (Option I) σ₀ B₀) (r₀ : ℕ)
    (A₂ : Algorithm W (Option I) σ₂ B₂) (r₂ : ℕ) (rk₂ : W → σ₂ → ℕ) (id' : W → ℕ) (L R K : ℕ)
    (hK : 0 < K) (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂) :
    IsBroadcast (fullB A₀ r₀ A₂ r₂ rk₂ id' L R K hK) :=
  full_broadcast _ _ _ _ _ _ _ _ _ _ (absent_broadcast h₀) h₂

/-- The composed algorithm on a connected planar network whose set `T` from `A₀` is a total
dominating set and whose ranks from `A₂` have weak `3L`-reachability sets of at most `d`
vertices. -/
theorem bounded_total (hE : EulerGirth) {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm W (Option I) σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm W (Option I) σ₂ B₂) (r₂ : ℕ)
    (rk₂ : W → σ₂ → ℕ) (id' : W → ℕ) (hid : Function.Injective id') (L R d : ℕ)
    (hK : 0 < 9 * L * d) (hL : 3 ≤ L) {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (e : V ↪ W) (G : SimpleGraph V) (inp : V → I) (hP : PlanarG G) (hG : G.Connected)
    (htot : IsTotalDom G (outB A₀ e G inp r₀))
    (hR : ∀ v, rk₂ (e v) (A₂.run (net e G) (inpE e inp) r₂ (e v)) ≤ R)
    (hd : ∀ v, (Finset.univ.filter (fun m => WReach G
      (fun u => rk₂ (e u) (A₂.run (net e G) (inpE e inp) r₂ (e u))) (3 * L) v m)).card ≤ d) :
    IsCDS G (outB (fullB A₀ r₀ A₂ r₂ rk₂ id' L R (9 * L * d) hK) e G inp
      (r₀ + r₂ + 9 * L * d * (3 * L + 2))) ∧
    ((outB (fullB A₀ r₀ A₂ r₂ rk₂ id' L R (9 * L * d) hK) e G inp
      (r₀ + r₂ + 9 * L * d * (3 * L + 2))).card : ℝ) <
        (2 + 4 / ((L : ℝ) - 1)) * (outB A₀ e G inp r₀).card := by
  have hd1 : 1 ≤ d := by
    rcases Nat.eq_zero_or_pos d with rfl | h
    · simp at hK
    · exact h
  set T := outB A₀ e G inp r₀ with hTdef
  set T' := outT (absent A₀) (net e G) (inpE e inp) r₀ with hT'def
  have hT : ∀ v, e v ∈ T' ↔ v ∈ T := by
    intro v
    have h : (absent A₀).out (e v) ((absent A₀).run (net e G) (inpE e inp) r₀ (e v)) =
        A₀.out (e v) (A₀.run (net e G) (inpE e inp) r₀ (e v)) := by
      rw [absent_run, inpE_e]; rfl
    simp only [hT'def, hTdef, outT, outB, Finset.mem_filter, Finset.mem_univ, true_and, h]
  have hTn : ∀ w, (¬ ∃ v, e v = w) → w ∈ T' := by
    intro w hw
    have h : (absent A₀).out w ((absent A₀).run (net e G) (inpE e inp) r₀ w) = true := by
      rw [absent_run, inpE_off e inp hw]; rfl
    simp only [hT'def, outT, Finset.mem_filter, Finset.mem_univ, true_and, h]
  have hdom' : IsDom (net e G) T' := by
    intro w hw
    by_cases hv : ∃ v, e v = w
    · obtain ⟨v, rfl⟩ := hv
      obtain ⟨a, ha, hva⟩ := htot v
      exact ⟨e a, (hT a).2 ha, net_adj_e.2 hva⟩
    · exact absurd (hTn w hv) hw
  have hex : ∀ v, ∃ u, ctrL (net e G) T' (e v) = e u := by
    intro v
    by_cases hv : e v ∈ T'
    · exact ⟨v, ctrL_fix hv⟩
    · obtain ⟨-, hadj⟩ := ctrL_spec hv (hdom' _ hv)
      obtain ⟨_, y, _, _, hy⟩ := net_adj.1 hadj
      exact ⟨y, hy.symm⟩
  choose ctr hc using hex
  have hctr : ∀ v, ctr v ∈ T := by
    intro v
    rw [← hT, ← hc]
    by_cases hv : e v ∈ T'
    · rw [ctrL_fix hv]; exact hv
    · exact (ctrL_spec hv (hdom' _ hv)).1
  have hfix : ∀ v ∈ T, ctr v = v := fun v hv =>
    e.injective ((hc v).symm.trans (ctrL_fix ((hT v).2 hv)))
  have hadj : ∀ v, v ∉ T → G.Adj v (ctr v) := by
    intro v hv
    have hv' : e v ∉ T' := fun h => hv ((hT v).1 h)
    have := (ctrL_spec hv' (hdom' _ hv')).2
    rw [hc] at this
    exact net_adj_e.1 this
  have htot' : ∀ a ∈ T, ∃ b ∈ T, G.Adj a b := fun a _ => by
    obtain ⟨b, hb, hab⟩ := htot a; exact ⟨b, hb, hab⟩
  have hidV : Function.Injective (fun v => id' (e v)) := hid.comp e.injective
  have hout := full_out (absent A₀) r₀ A₂ r₂ (fun w s => min (rk₂ w s) R) id' L R (9 * L * d) hK
    (by omega) (net e G) (inpE e inp) (d := d) hdom' (fun _ => min_le_right _ _)
    (wreach_card (e := e) (G := G)
      (ρ := fun u => rk₂ (e u) (A₂.run (net e G) (inpE e inp) r₂ (e u)))
      (ρ' := fun w => min (rk₂ w (A₂.run (net e G) (inpE e inp) r₂ w)) R)
      (fun v => min_eq_left (hR v)) hd1 hd) le_rfl
  have hset : outB (fullB A₀ r₀ A₂ r₂ rk₂ id' L R (9 * L * d) hK) e G inp
      (r₀ + r₂ + 9 * L * d * (3 * L + 2)) = sC G T ctr (fun v => id' (e v)) L := by
    ext v
    rw [← sC_em (e := e) (T' := T') (ctr' := ctrL (net e G) T') hT hc v, ← hout]
    exact mem_outB _ e G inp _ v
  have hEdge : GirthEdgeBound (clusterGraph G T ctr) (L + 1) :=
    hE _ _ (L + 1) (by omega) (planarG_of_isMinor (clusterGraph_isMinor G T ctr hctr hfix hadj) hP)
  rw [hset, sC_eq_connSet G T ctr _ hidV hctr (by omega)]
  exact connection_total G T ctr _ L _ hG hidV hctr hfix hadj htot' hL hEdge
    (rpK_isRealizing G T ctr _)

end Main

/-! ## Theorem 5 with a known bound on the identifiers -/

section Theorem5

variable {I : Type} {N : ℕ} [NeZero N]

/-- [2, Theorem 3 and Lemma 7] on connected planar networks with at least two vertices and
identifiers below `N`: after `r₂` rounds the ranks are at most `R` and every weak
`3L`-reachability set has at most `d` vertices. -/
def OrderB {σ₂ : Type} {B₂ : ℕ} (A₂ : Algorithm (Fin N) (Option I) σ₂ B₂) (r₂ : ℕ)
    (rk₂ : Fin N → σ₂ → ℕ) (L R d : ℕ) : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N) (G : SimpleGraph V)
    (inp : V → I), PlanarG G → G.Connected →
    (∀ v, rk₂ (e v) (A₂.run (net e G) (inpE e inp) r₂ (e v)) ≤ R) ∧
    ∀ v, (Finset.univ.filter (fun m => WReach G
      (fun u => rk₂ (e u) (A₂.run (net e G) (inpE e inp) r₂ (e u))) (3 * L) v m)).card ≤ d

/-- Theorem 5, ratio `12 + ε`, when the vertices know only the bound `N` on the identifiers: one
algorithm for all connected planar networks with at least two vertices, with the algorithm of
[1, Theorem F.1]. -/
theorem cds_theorem5_twelve_bounded (hE : EulerGirth) {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm (Fin N) (Option I) σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm (Fin N) (Option I) σ₂ B₂)
    (r₂ : ℕ) (rk₂ : Fin N → σ₂ → ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L R d : ℕ) (hL : 24 / ε + 1 ≤ L) (hK : 0 < 9 * L * d)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂)
    (hA₀ : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N)
      (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsTotalDom G (outB A₀ e G inp r₀) ∧ ((outB A₀ e G inp r₀).card : ℝ) ≤ 6 * gammaTF G)
    (hA₂ : OrderB A₂ r₂ rk₂ L R d) :
    IsBroadcast (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N) (G : SimpleGraph V)
      (inp : V → I), PlanarG G → G.Connected →
      IsCDS G (outB (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) e G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))) ∧
      ((outB (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) e G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))).card : ℝ) ≤ (12 + ε) * gammaTF G := by
  refine ⟨fullB_broadcast A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK h₀ h₂,
    fun V _ _ _ e G inp hP hG => ?_⟩
  have hL' : 4 * 6 / ε + 1 ≤ L := by norm_num; exact hL
  have hL3 := three_le_of 6 ε (by norm_num) hε hε1 L hL'
  obtain ⟨htot, hT⟩ := hA₀ V e G inp hP hG
  obtain ⟨hR, hd⟩ := hA₂ V e G inp hP hG
  obtain ⟨hcds, hS⟩ := bounded_total hE A₀ r₀ A₂ r₂ rk₂ Fin.val Fin.val_injective L R d hK hL3
    e G inp hP hG htot hR hd
  refine ⟨hcds, ?_⟩
  calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outB A₀ e G inp r₀).card : ℝ) := hS.le
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * (6 * gammaTF G) :=
        mul_le_mul_of_nonneg_left hT (coef_nonneg (by norm_num) hL3)
    _ = ((2 + 4 / ((L : ℝ) - 1)) * 6) * gammaTF G := by ring
    _ ≤ (6 * 2 + ε) * gammaTF G :=
        mul_le_mul_of_nonneg_right (ratio_le 6 2 ε (by norm_num) hε L hL') (gammaTF_nonneg G)
    _ = (12 + ε) * gammaTF G := by ring

/-- Theorem 5, ratio `2 + ε`, when the vertices know only the bound `N` on the identifiers, with
the algorithm of [1, Theorem D (ii)] for `δ = ε / 6`. -/
theorem cds_theorem5_two_bounded (hE : EulerGirth) {σ₀ σ₂ : Type} {B₀ B₂ : ℕ}
    (A₀ : Algorithm (Fin N) (Option I) σ₀ B₀) (r₀ : ℕ) (A₂ : Algorithm (Fin N) (Option I) σ₂ B₂)
    (r₂ : ℕ) (rk₂ : Fin N → σ₂ → ℕ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (L R d : ℕ) (hL : 12 / ε + 1 ≤ L) (hK : 0 < 9 * L * d)
    (h₀ : IsBroadcast A₀) (h₂ : IsBroadcast A₂)
    (hA₀ : ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N)
      (G : SimpleGraph V) (inp : V → I), PlanarG G → G.Connected →
      IsTotalDom G (outB A₀ e G inp r₀) ∧
        ((outB A₀ e G inp r₀).card : ℝ) ≤ (1 + ε / 6) * gammaT G)
    (hA₂ : OrderB A₂ r₂ rk₂ L R d) :
    IsBroadcast (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin N) (G : SimpleGraph V)
      (inp : V → I), PlanarG G → G.Connected →
      IsCDS G (outB (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) e G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))) ∧
      ((outB (fullB A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK) e G inp
        (r₀ + r₂ + 9 * L * d * (3 * L + 2))).card : ℝ) ≤ (2 + ε) * gammaT G := by
  refine ⟨fullB_broadcast A₀ r₀ A₂ r₂ rk₂ Fin.val L R (9 * L * d) hK h₀ h₂,
    fun V _ _ _ e G inp hP hG => ?_⟩
  have hL3 := three_le_of_twelve hε hε1 hL
  obtain ⟨htot, hT⟩ := hA₀ V e G inp hP hG
  obtain ⟨hR, hd⟩ := hA₂ V e G inp hP hG
  obtain ⟨hcds, hS⟩ := bounded_total hE A₀ r₀ A₂ r₂ rk₂ Fin.val Fin.val_injective L R d hK hL3
    e G inp hP hG htot hR hd
  refine ⟨hcds, ?_⟩
  calc _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((outB A₀ e G inp r₀).card : ℝ) := hS.le
    _ ≤ (2 + 4 / ((L : ℝ) - 1)) * ((1 + ε / 6) * gammaT G) :=
        mul_le_mul_of_nonneg_left hT (coef_nonneg (by norm_num) hL3)
    _ = ((2 + 4 / ((L : ℝ) - 1)) * (1 + ε / 6)) * gammaT G := by ring
    _ ≤ (2 + ε) * gammaT G :=
        mul_le_mul_of_nonneg_right (two_add_le ε hε hε1 L hL) (Nat.cast_nonneg _)

/-- The bits per message are logarithmic in the bound `N`: with `1 ≤ L ≤ N` and `R + 1 ≤ N ^ c`,
at most `max B₀ B₂ + (c + 6) (log₂ N + 1) + 7`. -/
theorem bits_bounded (L R B₀ B₂ c : ℕ) (hL : 1 ≤ L) (hLN : L ≤ N) (hR : R + 1 ≤ N ^ c) :
    bitsF (Fin N) L R B₀ B₂ ≤ max B₀ B₂ + (c + 6) * (Nat.log 2 N + 1) + 7 := by
  have h := CdsTheorem5.bitsF_le (V := Fin N) L R B₀ B₂ c hL (by simpa using hLN)
    (by simpa using hR)
  simpa using h

end Theorem5

/-! ## Non-vacuity -/

/-- Every vertex outputs `true`, for the bound `N` on the identifiers. -/
def allTrueB (N : ℕ) : Algorithm (Fin N) (Option Bool) Unit 1 where
  init _ _ := ()
  send _ _ _ := fun _ => false
  step _ _ _ := ()
  out _ _ := true

theorem outB_allTrueB {N : ℕ} {V : Type} [Fintype V] (e : V ↪ Fin N) (G : SimpleGraph V)
    (inp : V → Bool) : outB (allTrueB N) e G inp 0 = Finset.univ := by
  ext v; simp [outB, allTrueB]

/-- For `N = 2`, `ε = 1`, `L = 25` and `d = 2`, the hypotheses of both theorems on the two given
algorithms hold, and there is a network. The two identifiers may be used in either order. -/
theorem bounded_nonvacuous :
    IsBroadcast (allTrueB 2) ∧ (24 / (1 : ℝ) + 1 ≤ (25 : ℕ)) ∧ 0 < 9 * 25 * 2 ∧
    (∀ (V : Type) [Fintype V] [DecidableEq V] [Nontrivial V] (e : V ↪ Fin 2)
      (G : SimpleGraph V) (inp : V → Bool), PlanarG G → G.Connected →
      IsTotalDom G (outB (allTrueB 2) e G inp 0) ∧
        ((outB (allTrueB 2) e G inp 0).card : ℝ) ≤ 6 * gammaTF G ∧
        ((outB (allTrueB 2) e G inp 0).card : ℝ) ≤ (1 + 1 / 6) * gammaT G) ∧
    OrderB (allTrueB 2) 0 (fun _ _ => 0) 25 0 2 ∧
    ∃ (_ : Fin 2 ↪ Fin 2) (G : SimpleGraph (Fin 2)), PlanarG G ∧ G.Connected := by
  have hcard : ∀ (V : Type) [Fintype V] [Nontrivial V], (V ↪ Fin 2) → Fintype.card V = 2 := by
    intro V _ _ e
    have h1 := Fintype.card_le_of_embedding e
    have h2 : 1 < Fintype.card V := Fintype.one_lt_card
    simp at h1; omega
  refine ⟨fun _ _ _ _ => rfl, by norm_num, by norm_num, ?_, ?_, Function.Embedding.refl _, ⊤,
    planarG_of_card_lt _ (by simp), connected_top⟩
  · intro V _ _ _ e G inp hP hG
    obtain ⟨h1, -, h2, -, h3⟩ := uniform_nonvacuous.2.1 V G (fun v => (e v).val) inp
      ⟨hcard V e, hG, Fin.val_injective.comp e.injective⟩
    rw [outU_allTrueU] at h1 h2 h3
    rw [outB_allTrueB]
    exact ⟨h1, h2, h3⟩
  · intro V _ _ _ e G inp _ _
    refine ⟨fun _ => le_rfl, fun v => (Finset.card_filter_le _ _).trans ?_⟩
    rw [Finset.card_univ, hcard V e]

end CdsBounded
