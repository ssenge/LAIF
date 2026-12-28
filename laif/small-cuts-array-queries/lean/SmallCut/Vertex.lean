import SmallCut.ScanAlg

/-!
# Scan-first search forests and vertex connectivity (Lemma 5)
-/

open Classical

namespace SmallCut

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The forests of a correct scan, as a sequence of `k` forests. -/
noncomputable def sF (G : SimpleGraph V) (pos : V → ℕ) (k i : ℕ) : SimpleGraph V :=
  if i < k then scanF G pos i else ⊥

theorem ScanGood.eq {G : SimpleGraph V} {k : ℕ} {s : ScanSt V} (h : ScanGood G k s) :
    s.Fs = sF G s.pos k := by
  funext i
  ext a b
  rw [h.2.2 i a b]
  unfold sF
  split_ifs with hi <;> simp [hi]

theorem sF_adj {G : SimpleGraph V} {pos : V → ℕ} {k i : ℕ} {a b : V} :
    (sF G pos k i).Adj a b ↔ i < k ∧ (scanF G pos i).Adj a b := by
  unfold sF; split_ifs with hi <;> simp [hi]

theorem Un_sF_adj {G : SimpleGraph V} {pos : V → ℕ} {k i : ℕ} (hi : i ≤ k) {a b : V} :
    (Un (sF G pos k) i).Adj a b ↔ ∃ j < i, (scanF G pos j).Adj a b := by
  rw [Un_adj]
  refine exists_congr fun j => and_congr_right fun hj => ?_
  rw [sF_adj]
  exact and_iff_right (by omega)

/-- A graph in which every vertex has at most one neighbour of smaller position is acyclic. -/
theorem acyclic_of_parent {F : SimpleGraph V} {pos : V → ℕ} (hinj : Function.Injective pos)
    (h : ∀ u u' w, pos u < pos w → pos u' < pos w → F.Adj u w → F.Adj u' w → u = u') :
    F.IsAcyclic := by
  intro v c hc
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image pos
    ⟨v, List.mem_toFinset.2 c.start_mem_support⟩
  rw [List.mem_toFinset] at hw
  have hc' := hc.rotate (u := w) hw
  set d := c.rotate w hw with hd
  have hmem : ∀ x ∈ d.support, x ≠ w → F.Adj x w → pos x < pos w := by
    intro x hx hne _
    have : x ∈ c.support := (SimpleGraph.Walk.mem_support_rotate_iff _ _ _).1 hx
    exact lt_of_le_of_ne (hmax x (List.mem_toFinset.2 this)) (fun e => hne (hinj e))
  have h1 := d.adj_snd hc'.not_nil
  have h2 := d.adj_penultimate hc'.not_nil
  refine hc'.snd_ne_penultimate (h _ _ w ?_ ?_ h1.symm h2)
  · exact hmem _ (d.getVert_mem_support _) h1.ne' h1.symm
  · exact hmem _ (d.getVert_mem_support _) h2.ne h2

theorem scanF_degsum (G : SimpleGraph V) {pos : V → ℕ} (hinj : Function.Injective pos) (i : ℕ) :
    ∑ v, hd (scanF G pos i) v ≤ 2 * Fintype.card V := by
  set F := scanF G pos i with hF
  have hsplit : ∀ v, hd F v = (Finset.univ.filter fun u => F.Adj u v ∧ pos u < pos v).card
      + (Finset.univ.filter fun u => F.Adj v u ∧ pos v < pos u).card := by
    intro v
    unfold hd
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext u
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
      constructor
      · intro h
        rcases lt_or_gt_of_ne (fun e => h.ne (hinj e) : pos v ≠ pos u) with h' | h'
        · exact Or.inr ⟨h, h'⟩
        · exact Or.inl ⟨h.symm, h'⟩
      · rintro (⟨h, -⟩ | ⟨h, -⟩)
        · exact h.symm
        · exact h
    · refine Finset.disjoint_left.2 fun u h1 h2 => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      omega
  have hone : ∀ v, (Finset.univ.filter fun u => F.Adj u v ∧ pos u < pos v).card ≤ 1 := by
    intro v
    refine Finset.card_le_one.2 fun a ha b hb => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact scan_parent_unique hinj ha.2 hb.2 ha.1 hb.1
  have hswap : ∑ v, (Finset.univ.filter fun u => F.Adj v u ∧ pos v < pos u).card
      = ∑ v, (Finset.univ.filter fun u => F.Adj u v ∧ pos u < pos v).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hle : ∑ v, (Finset.univ.filter fun u => F.Adj u v ∧ pos u < pos v).card ≤ Fintype.card V := by
    refine le_trans (Finset.sum_le_card_nsmul _ _ 1 fun v _ => hone v) (by simp)
  rw [Finset.sum_congr rfl fun v _ => hsplit v, Finset.sum_add_distrib, hswap]
  omega

/-- **Lemma 4.** The forests of a correct scan are maximal spanning forests of the remaining graphs. -/
theorem sF_forests (G : SimpleGraph V) (pos : V → ℕ) (k : ℕ) (hinj : Function.Injective pos)
    (hscan : ∀ x y, pos x < pos y → min k (cnt G pos (pos x) y) ≤ min k (cnt G pos (pos x) x)) :
    Forests G (sF G pos k) k := by
  refine ⟨fun i hi => ?_, fun i hi => by unfold sF; rw [if_neg (by omega)]⟩
  have hF : sF G pos k i = scanF G pos i := by unfold sF; rw [if_pos hi]
  rw [hF]
  refine ⟨scanF_le i, ?_, ?_, ?_, scanF_degsum G hinj i⟩
  · intro a b hab h
    obtain ⟨j, hj, h⟩ := (Un_sF_adj hi.le).1 h
    exact scan_disj hinj i j (by omega) a b hab h
  · exact acyclic_of_parent hinj fun u u' w hu hu' h h' => scan_parent_unique hinj hu hu' h h'
  · intro a b hab h
    refine scan_hmax hinj k hscan i hi a b hab fun j hj hj' => h ((Un_sF_adj hi.le).2 ⟨j, hj, hj'⟩)

/-! ## Scan-first search forests -/

/-- `F` is a scan-first search forest of `G`: there is an order of the vertices in which a marked unscanned
vertex is scanned whenever one exists (`y` marked and unscanned when `x` is scanned implies `x` marked), and
`F` consists of the edges through which vertices get marked. -/
def ScanFirst (G F : SimpleGraph V) : Prop :=
  ∃ pos : V → ℕ, Function.Injective pos ∧
    (∀ x y, pos x < pos y → (∃ u, G.Adj u y ∧ pos u < pos x) → ∃ u, G.Adj u x ∧ pos u < pos x) ∧
    ∀ a b, F.Adj a b ↔ G.Adj a b ∧
      ((pos a < pos b ∧ ∀ u, G.Adj u b → ¬ pos u < pos a) ∨
        (pos b < pos a ∧ ∀ u, G.Adj u a → ¬ pos u < pos b))

/-- **Lemma 5.** Forest `i` of the scan is a scan-first search forest of `G` minus the earlier forests. -/
theorem sF_scanFirst (G : SimpleGraph V) (pos : V → ℕ) (k : ℕ) (hinj : Function.Injective pos)
    (hscan : ∀ x y, pos x < pos y → min k (cnt G pos (pos x) y) ≤ min k (cnt G pos (pos x) x))
    (i : ℕ) (hi : i < k) : ScanFirst (G \ Un (sF G pos k) i) (sF G pos k i) := by
  set G' := G \ Un (sF G pos k) i with hG'
  have hadj : ∀ a b, pos a < pos b → (G'.Adj a b ↔ G.Adj a b ∧ i ≤ cnt G pos (pos a) b) := by
    intro a b hab
    rw [hG', SimpleGraph.sdiff_adj, Un_sF_adj hi.le]
    refine and_congr_right fun h => ⟨fun hn => ?_, fun hc ⟨j, hj, h'⟩ => ?_⟩
    · by_contra hc
      exact hn ⟨_, by omega, (scan_adj_iff hab).2 ⟨h, rfl⟩⟩
    · have := ((scan_adj_iff hab).1 h').2; omega
  have hmark : ∀ x y, pos x < pos y →
      ((∃ u, G'.Adj u y ∧ pos u < pos x) ↔ i < cnt G pos (pos x) y) := by
    intro x y hxy
    constructor
    · rintro ⟨u, h, hu⟩
      obtain ⟨h1, h2⟩ := (hadj u y (by omega)).1 h
      exact lt_of_le_of_lt h2 (cnt_lt_of h1 hu)
    · intro h
      obtain ⟨u, h1, h2, h3⟩ := exists_parent hinj (pos x) h
      exact ⟨u, (hadj u y (by omega)).2 ⟨h1, h3.ge⟩, h2⟩
  refine ⟨pos, hinj, fun x y hxy hy => ?_, fun a b => ?_⟩
  · have h1 := (hmark x y hxy).1 hy
    have h2 := hscan x y hxy
    have h3 : i < cnt G pos (pos x) x := by omega
    obtain ⟨u, h4, h5, h6⟩ := exists_parent hinj (pos x) h3
    exact ⟨u, (hadj u x h5).2 ⟨h4, h6.ge⟩, h5⟩
  · have key : ∀ a b, pos a < pos b → ((sF G pos k i).Adj a b ↔
        G'.Adj a b ∧ ∀ u, G'.Adj u b → ¬ pos u < pos a) := by
      intro a b hab
      have h1 : (∀ u, G'.Adj u b → ¬ pos u < pos a) ↔ cnt G pos (pos a) b ≤ i := by
        rw [← not_lt, ← hmark a b hab]
        simp only [not_exists, not_and]
      rw [sF_adj, scan_adj_iff hab, h1, hadj a b hab]
      constructor
      · rintro ⟨-, h, e⟩; exact ⟨⟨h, e.ge⟩, e.le⟩
      · rintro ⟨⟨h, e⟩, e'⟩; exact ⟨hi, h, by omega⟩
    rcases lt_trichotomy (pos a) (pos b) with h | h | h
    · rw [key a b h]
      simp [h, h.not_gt]
    · obtain rfl := hinj h
      simp
    · rw [SimpleGraph.adj_comm, key b a h, G'.adj_comm a b]
      simp [h, h.not_gt]

/-! ## Vertex connectivity -/

/-- Removing `X` leaves a disconnected graph or at most one vertex. -/
def Sep (G : SimpleGraph V) (X : Finset V) : Prop :=
  (∃ a b : {v : V // v ∉ X}, ¬ (G.comap Subtype.val).Reachable a b) ∨ (Finset.univ \ X).card ≤ 1

/-- The vertex connectivity. -/
noncomputable def kappa (G : SimpleGraph V) : ℕ := sInf {k | ∃ X : Finset V, X.card = k ∧ Sep G X}

theorem sep_univ (G : SimpleGraph V) : Sep G Finset.univ := Or.inr (by simp)

theorem kappa_mono {G H : SimpleGraph V} (h : H ≤ G) : kappa H ≤ kappa G := by
  have hne : {k | ∃ X : Finset V, X.card = k ∧ Sep G X}.Nonempty := ⟨_, _, rfl, sep_univ G⟩
  obtain ⟨X, hX, hs⟩ := Nat.sInf_mem hne
  refine Nat.sInf_le ⟨X, hX, ?_⟩
  rcases hs with ⟨a, b, hab⟩ | h1
  · exact Or.inl ⟨a, b, fun r => hab (r.mono (fun _ _ e => h e))⟩
  · exact Or.inr h1

theorem kappa_lt (G : SimpleGraph V) [Nonempty V] : kappa G < Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h : kappa G ≤ (Finset.univ.erase v).card := by
    refine Nat.sInf_le ⟨_, rfl, Or.inr ?_⟩
    rw [Finset.sdiff_erase (Finset.mem_univ v)]
    simp
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ] at h
  have := Fintype.card_pos_iff.2 ⟨v⟩
  omega

/-- **Certificate theorem for scan-first search forests [11].** If `F i` is a scan-first search forest of
`G - (F 0 ∪ … ∪ F (i-1))` for `i < k` and `G` is `k`-vertex-connected, so is `F 0 ∪ … ∪ F (k-1)`. -/
def CKT (V : Type) [Fintype V] [DecidableEq V] : Prop :=
  ∀ (G : SimpleGraph V) (F : ℕ → SimpleGraph V) (k : ℕ),
    (∀ i < k, ScanFirst (G \ Un F i) (F i)) → k ≤ kappa G → k ≤ kappa (Un F k)

/-- **Corollary 6, the certificate.** `min k κ(G) ≤ κ(H_k) ≤ κ(G)` for the union `H_k` of a correct scan. -/
theorem kappa_cert (h11 : CKT V) (G : SimpleGraph V) (pos : V → ℕ) (k : ℕ) (hinj : Function.Injective pos)
    (hscan : ∀ x y, pos x < pos y → min k (cnt G pos (pos x) y) ≤ min k (cnt G pos (pos x) x)) :
    min k (kappa G) ≤ kappa (Un (sF G pos k) k) ∧ kappa (Un (sF G pos k) k) ≤ kappa G := by
  have hle := (sF_forests G pos k hinj hscan).le le_rfl
  refine ⟨?_, kappa_mono hle⟩
  set c := min k (kappa G) with hc
  have h1 := h11 G (sF G pos k) c (fun i hi => sF_scanFirst G pos k hinj hscan i (by omega))
    (min_le_right _ _)
  exact le_trans h1 (kappa_mono (Finset.sup_mono (Finset.range_mono (min_le_left _ _))))

end SmallCut
