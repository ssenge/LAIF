import SsspFlow.PassDefs

set_option autoImplicit false

open scoped ENNReal

/-!
# Portal potentials at corners

Offsets at every portal corner give the same filled potentials as one offset per portal face.
The inequalities on corner identifiers force equal potentials on each face. The path words
supply both capacity constraints for each path edge, so the root can maximize the value
and normalize the potentials using only those words and the table of bounds.
-/

namespace SsspFlow.Congest

open XNode Kind FourColor FlowScaling
open Cslib.Congest Cslib.Congest.Algorithm

namespace Net

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V}

open Classical in
/-- The offset `ψ(p)` at every portal corner of the face `p`. -/
noncomputable def RPath.cornerOff (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n)
    (ψ : N.toRot.dual.Vertex → ℤ) (a : Fin n) : ℕ∞ :=
  if h : ∃ z, R.Corner z ∧ a = idx N e corner z then ((ψ (N.toRot.dual.tail h.choose)).toNat : ℕ∞) else ⊤

private theorem corner_injective {n : ℕ} (e : V × V × Kind ≃ Fin n) :
    Function.Injective (idx N e corner) := by
  intro x y h
  have he : (x.fst, x.snd, corner) = (y.fst, y.snd, corner) := e.injective h
  exact SimpleGraph.Dart.ext _ _ (congrArg (fun t : V × V × Kind => (t.1, t.2.1)) he)

theorem RPath.cornerOff_eq (R : N.RPath) {n : ℕ} (e : V × V × Kind ≃ Fin n)
    (ψ : N.toRot.dual.Vertex → ℤ) {z : N.G.Dart} (hz : R.Corner z) :
    R.cornerOff e ψ (idx N e corner z) = ((ψ (N.toRot.dual.tail z)).toNat : ℕ∞) := by
  classical
  have h : ∃ x, R.Corner x ∧ idx N e corner z = idx N e corner x := ⟨z, hz, rfl⟩
  unfold RPath.cornerOff
  rw [dif_pos h, ((corner_injective (N := N) e) h.choose_spec.2).symm]

theorem RPath.fill_cornerOff (R : N.RPath) (hL : 1 ≤ R.L) (hcon : N.toRot.Connected)
    {X : N.G.Dart → ℤ} (hX : ∀ d, 0 ≤ X d) {n : ℕ} (e : V × V × Kind ≃ Fin n)
    {ψ : N.toRot.dual.Vertex → ℤ} (hψ : ∀ p ∈ R.portals, 0 ≤ ψ p) (y : N.G.Dart) :
    (dualNet N e).dsrcTop (R.exactLen e X) (R.cornerOff e ψ) (idx N e corner y) =
        (((fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
          (N.toRot.dual.tail y)).toNat : ℕ) : ℝ≥0∞) ∧
      0 ≤ fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
        (N.toRot.dual.tail y) := by
  classical
  obtain ⟨cor, hcor⟩ := R.exists_cor
  obtain ⟨hf, hn⟩ := R.fill_dsrcTop hL hcon hX e hcor hψ y
  refine ⟨le_antisymm (le_trans ?_ hf.le) ?_, hn⟩
  · unfold Net.dsrcTop dsrc
    refine le_iInf fun a => (iInf_le _ a).trans ?_
    unfold offTop
    refine add_le_add (ENat.toENNReal_le.2 ?_) le_rfl
    unfold RPath.exactOff
    refine Finset.le_inf' _ _ fun p hp => ?_
    by_cases ha : a = idx N e corner (cor p)
    · rw [if_pos ha, ha, R.cornerOff_eq e ψ (hcor p hp).1, (hcor p hp).2]
    · rw [if_neg ha]
      exact le_top
  · unfold Net.dsrcTop dsrc
    refine le_iInf fun a => ?_
    by_cases ha : ∃ z, R.Corner z ∧ a = idx N e corner z
    · obtain ⟨z, hz, rfl⟩ := ha
      let p := N.toRot.dual.tail z
      let c := fun f => if f = p then z else cor f
      have hc : ∀ f ∈ R.portals, R.Corner (c f) ∧ N.toRot.dual.tail (c f) = f := by
        intro f h
        unfold c
        split_ifs with he
        · exact ⟨hz, he.symm⟩
        · exact hcor f h
      have hf' := (R.fill_dsrcTop hL hcon hX e hc hψ y).1
      rw [← hf']
      unfold Net.dsrcTop dsrc
      refine (iInf_le _ (idx N e corner z)).trans ?_
      unfold offTop
      refine add_le_add (ENat.toENNReal_le.2 ?_) le_rfl
      rw [R.cornerOff_eq e ψ hz]
      refine (Finset.inf'_le _ (R.corner_portal hz)).trans ?_
      have he : idx N e corner z = idx N e corner (c p) := by simp [c]
      rw [if_pos he]
    · have htop : R.cornerOff e ψ a = ⊤ := dif_neg ha
      unfold offTop
      rw [htop, ENat.toENNReal_top, top_add]
      exact le_top

end Net

/-- `exactPass_of_bound` with offsets at all portal corners. -/
theorem exactPass_corners (hE : ExactSsspBound) (K : ℕ) :
    ∃ C c : ℕ, ∀ n D : ℕ, 1 ≤ D →
      ∃ (σ : Type) (A : Algorithm (Fin n) (OracleIn (Fin n)) σ (C * logN n ^ c))
        (out : Fin n → σ → ℕ∞ × Option (Fin n)),
        ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
          N.toRot.Planar → N.toRot.Connected → (∀ v, ∃ u, N.G.Adj v u) → N.DiamLE D → ∀ hL : 1 ≤ R.L,
          ∀ (X : N.G.Dart → ℤ) (ψ : N.toRot.dual.Vertex → ℤ),
            (∀ d, 0 ≤ X d) → N.capM (Net.natG fun d => 9 * X d) ≤ (n + 2) ^ K →
            (∀ p ∈ R.portals, 0 ≤ ψ p ∧ ψ p ≤ (((n + 2) ^ K : ℕ) : ℤ)) →
            ∀ y : N.G.Dart,
              (((out (idx N e corner y) (A.run (dualNet N e).G
                ((dualNet N e).oracleIn (R.exactLen e X) (R.cornerOff e ψ))
                (C * logN n ^ c * (5 * D + 6)) (idx N e corner y))).1 : ℕ∞) : ℝ≥0∞) =
                (((fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
                  (N.toRot.dual.tail y)).toNat : ℕ) : ℝ≥0∞) ∧
              0 ≤ fill R.portals (R.portals_nonempty hL) ψ (fun u v => 9 * R.plane.least X u v)
                (N.toRot.dual.tail y) := by
  classical
  obtain ⟨C, c, h⟩ := hE K
  refine ⟨C, c, fun n D _ => ?_⟩
  obtain ⟨σ, A, out, hA⟩ := h n (5 * D + 6) (by omega)
  refine ⟨σ, A, out, ?_⟩
  intro V _ _ N e R hpl hcon hiso hdiam hL X ψ hX hsize hψ y
  have hval : OracleValid (dualNet N e) 0 ((n + 2) ^ K) (R.exactLen e X) (R.cornerOff e ψ) := by
    refine ⟨fun u v _ => Or.inr ⟨by simp, ?_⟩, fun v => ?_⟩
    · have h1 := capLen_dual_le e (R.heavy (Net.natG fun d => 9 * X d)) (N.capM (Net.natG fun d => 9 * X d))
        (R.heavy_le (Net.natG_off _)) u v
      unfold Net.RPath.exactLen
      exact_mod_cast h1.trans hsize
    · by_cases hv : ∃ z, R.Corner z ∧ v = idx N e corner z
      · obtain ⟨z, hz, rfl⟩ := hv
        rw [R.cornerOff_eq e ψ hz]
        have h2 : (ψ (N.toRot.dual.tail z)).toNat ≤ (n + 2) ^ K := by
          have := (hψ _ (R.corner_portal hz)).2
          omega
        exact Or.inr (by exact_mod_cast h2)
      · exact Or.inl (dif_neg hv)
  have hspec := hA (dualNet N e) (R.exactLen e X) (R.cornerOff e ψ) (dualNet_planar hpl hiso hdiam hcon)
    (dualNet_diam hdiam) hval
  rw [hspec.dist_eq (idx N e corner y)]
  exact R.fill_cornerOff hL hcon hX e (ψ := ψ) (fun p hp => (hψ p hp).1) y

/-! ### Lemma 4: the computation of the root -/

/-- The word of a path node: its identifier; at the corner of `a k` the other corner and the capacity of
`a k`; at the corner of `rot⁻¹ (a k)` the capacity of the reverse of `a k`. -/
abbrev RootWord (n : ℕ) := Fin n × Option (Fin n × ℕ) × Option ℕ

/-- The bound between two faces: the least table value over their portal corners. -/
noncomputable def Net.RPath.cornerB {V : Type} [Fintype V] [DecidableEq V] {N : Net V} (R : N.RPath) {n : ℕ}
    (e : V × V × Kind ≃ Fin n) (tab : Fin n → Fin n → ℕ) (u w : N.toRot.dual.Vertex) : ℤ :=
  sInf {t : ℤ | ∃ z z', R.Corner z ∧ R.Corner z' ∧ N.toRot.dual.tail z = u ∧ N.toRot.dual.tail z' = w ∧
    t = (tab (idx N e corner z) (idx N e corner z') : ℤ)}

namespace PortalRoot

variable {n : ℕ}

/-- Two words recording the two directed capacities of a path edge. -/
def Link (m : ℕ) (w : ℕ → RootWord n) (a b : Fin n) (c d : ℤ) : Prop :=
  ∃ j i x y, j ≤ m ∧ i ≤ m ∧ (w j).1 = a ∧ (w i).1 = b ∧
    (w j).2.1 = some (b, x) ∧ (w i).2.2 = some y ∧ c = (x : ℤ) ∧ d = (y : ℤ)

def Active (m : ℕ) (w : ℕ → RootWord n) (v : Fin n) : Prop :=
  ∃ a b c d, Link m w a b c d ∧ (v = a ∨ v = b)

def System (m : ℕ) (w : ℕ → RootWord n) (t : Fin n → Fin n → ℕ) (J : ℤ) (φ : Fin n → ℤ) : Prop :=
  (∀ a, Active m w a → ∀ b, Active m w b → φ b - φ a ≤ (t a b : ℤ)) ∧
  ∀ a b c d, Link m w a b c d → φ b - φ a ≤ 9 * c + J ∧ φ a - φ b ≤ 9 * d - J

def Best (m : ℕ) (w : ℕ → RootWord n) (t : Fin n → Fin n → ℕ) (p : (Fin n → ℤ) × ℤ) : Prop :=
  System m w t p.2 p.1 ∧ (∀ J φ, System m w t J φ → J ≤ p.2) ∧
    (∀ a, Active m w a → 0 ≤ p.1 a) ∧ ∃ a, Active m w a ∧ p.1 a = 0

open Classical in
noncomputable def pick (m : ℕ) (w : ℕ → RootWord n) (t : Fin n → Fin n → ℕ) : (Fin n → ℤ) × ℤ :=
  if h : ∃ p, Best m w t p then h.choose else (fun _ => 0, 0)

noncomputable def solve (m : ℕ) (w : ℕ → RootWord n) (t : Fin n → Fin n → ℕ) : (Fin n → ℕ) × ℕ :=
  (fun a => ((pick m w t).1 a).toNat, (pick m w t).2.toNat)

variable {V : Type} [Fintype V] [DecidableEq V] {N : Net V} {R : N.RPath}
  {e : V × V × Kind ≃ Fin n} {C : N.G.Dart → ℤ} {t : Fin n → Fin n → ℕ}
  {m : ℕ} {w : ℕ → RootWord n}

def Encodes (R : N.RPath) (e : V × V × Kind ≃ Fin n) (C : N.G.Dart → ℤ)
    (m : ℕ) (w : ℕ → RootWord n) : Prop :=
  ∀ a b c d, Link m w a b c d ↔ ∃ k, k < R.L ∧ a = idx N e corner (R.a k) ∧
    b = idx N e corner (N.rotPerm.symm (R.a k)) ∧ c = C (R.a k) ∧ d = C (R.a k).symm

def Bounds (R : N.RPath) (e : V × V × Kind ≃ Fin n) (C : N.G.Dart → ℤ) (t : Fin n → Fin n → ℕ) : Prop :=
  ∀ z z', R.Corner z → R.Corner z' →
    36 * R.plane.least C (N.toRot.dual.tail z) (N.toRot.dual.tail z') ≤
        5 * (t (idx N e corner z) (idx N e corner z') : ℤ) ∧
      (t (idx N e corner z) (idx N e corner z') : ℤ) ≤
        9 * R.plane.least C (N.toRot.dual.tail z) (N.toRot.dual.tail z')

theorem active_iff (hw : Encodes R e C m w) (a : Fin n) :
    Active m w a ↔ ∃ z, R.Corner z ∧ a = idx N e corner z := by
  constructor
  · rintro ⟨x, y, c, d, hl, h⟩
    obtain ⟨k, hk, hx, hy, -, -⟩ := (hw x y c d).1 hl
    rcases h with rfl | rfl
    · exact ⟨_, ⟨k, hk, Or.inl rfl⟩, hx⟩
    · exact ⟨_, ⟨k, hk, Or.inr rfl⟩, hy⟩
  · rintro ⟨z, ⟨k, hk, hz⟩, rfl⟩
    refine ⟨_, _, _, _, (hw _ _ _ _).2 ⟨k, hk, rfl, rfl, rfl, rfl⟩, ?_⟩
    exact hz.imp (congrArg (idx N e corner)) (congrArg (idx N e corner))

theorem cornerB_mem (e : V × V × Kind ≃ Fin n) (t : Fin n → Fin n → ℕ)
    {u v : N.toRot.dual.Vertex} (hu : u ∈ R.portals) (hv : v ∈ R.portals) :
    ∃ z z', R.Corner z ∧ R.Corner z' ∧ N.toRot.dual.tail z = u ∧ N.toRot.dual.tail z' = v ∧
      R.cornerB e t u v = (t (idx N e corner z) (idx N e corner z') : ℤ) := by
  obtain ⟨x, hx, hxu⟩ := R.portal_corner hu
  obtain ⟨y, hy, hyv⟩ := R.portal_corner hv
  unfold Net.RPath.cornerB
  refine Int.csInf_mem (s := {b : ℤ | ∃ z z', R.Corner z ∧ R.Corner z' ∧ N.toRot.dual.tail z = u ∧
    N.toRot.dual.tail z' = v ∧ b = (t (idx N e corner z) (idx N e corner z') : ℤ)})
    ⟨_, x, y, hx, hy, hxu, hyv, rfl⟩ ⟨0, ?_⟩
  rintro b ⟨z, z', -, -, -, -, rfl⟩
  exact Int.natCast_nonneg _

theorem cornerB_le (e : V × V × Kind ≃ Fin n) (t : Fin n → Fin n → ℕ)
    {z z' : N.G.Dart} (hz : R.Corner z) (hz' : R.Corner z') :
    R.cornerB e t (N.toRot.dual.tail z) (N.toRot.dual.tail z') ≤
      (t (idx N e corner z) (idx N e corner z') : ℤ) := by
  unfold Net.RPath.cornerB
  refine csInf_le ⟨0, ?_⟩ ⟨z, z', hz, hz', rfl, rfl, rfl⟩
  rintro b ⟨x, y, -, -, -, -, rfl⟩
  exact Int.natCast_nonneg _

theorem face_bounds (ht : Bounds R e C t) (u : N.toRot.dual.Vertex) (hu : u ∈ R.portals)
    (v : N.toRot.dual.Vertex) (hv : v ∈ R.portals) :
    36 * R.plane.least C u v ≤ 5 * R.cornerB e t u v ∧ R.cornerB e t u v ≤ 9 * R.plane.least C u v := by
  obtain ⟨x, y, hx, hy, rfl, rfl, he⟩ := cornerB_mem e t hu hv
  rw [he]
  exact ht _ _ hx hy

def Agrees (R : N.RPath) (e : V × V × Kind ≃ Fin n) (φ : Fin n → ℤ)
    (ψ : N.toRot.dual.Vertex → ℤ) : Prop :=
  ∀ z, R.Corner z → φ (idx N e corner z) = ψ (N.toRot.dual.tail z)

variable {J : ℤ} {φ : Fin n → ℤ} {ψ : N.toRot.dual.Vertex → ℤ}

theorem to_words (hw : Encodes R e C m w) (hs : R.plane.Sys R.portals C (R.cornerB e t) J ψ) :
    ∃ φ, System m w t J φ ∧ Agrees R e φ ψ := by
  let f := Function.extend (idx N e corner) (fun z => ψ (N.toRot.dual.tail z)) (fun _ => 0)
  have hf : Agrees R e f ψ := fun z _ =>
    (Net.corner_injective (N := N) e).extend_apply (fun x => ψ (N.toRot.dual.tail x)) (fun _ => 0) z
  refine ⟨f, ⟨?_, ?_⟩, hf⟩
  · intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := (active_iff hw a).1 ha
    obtain ⟨y, hy, rfl⟩ := (active_iff hw b).1 hb
    rw [hf x hx, hf y hy]
    exact (hs.1 _ (R.corner_portal hx) _ (R.corner_portal hy)).trans (cornerB_le e t hx hy)
  · intro a b c d hl
    obtain ⟨k, hk, rfl, rfl, rfl, rfl⟩ := (hw a b c d).1 hl
    rw [hf _ ⟨k, hk, Or.inl rfl⟩, hf _ ⟨k, hk, Or.inr rfl⟩, Net.tail_rot_symm]
    have h₁ := hs.2 (R.a k) (show R.sig (R.a k) ≠ 0 by rw [R.sig_a hk]; norm_num)
    have h₂ := hs.2 (R.a k).symm (show R.sig (R.a k).symm ≠ 0 by rw [R.sig_a_symm hk]; norm_num)
    change ψ (N.toRot.dual.tail (R.a k).symm) - ψ (N.toRot.dual.tail (R.a k)) ≤
      9 * C (R.a k) - R.sig (R.a k) * J at h₁
    change ψ (N.toRot.dual.tail (R.a k)) - ψ (N.toRot.dual.tail (R.a k).symm) ≤
      9 * C (R.a k).symm - R.sig (R.a k).symm * J at h₂
    rw [R.sig_a hk, neg_one_mul, sub_neg_eq_add] at h₁
    rw [R.sig_a_symm hk, one_mul] at h₂
    exact ⟨h₁, h₂⟩

theorem to_faces (hL : 1 ≤ R.L) (hC : ∀ d, 0 ≤ C d) (hw : Encodes R e C m w)
    (ht : Bounds R e C t) (hs : System m w t J φ) :
    ∃ ψ, R.plane.Sys R.portals C (R.cornerB e t) J ψ ∧ Agrees R e φ ψ := by
  have hh : ∀ z z', R.Corner z → R.Corner z' →
      φ (idx N e corner z') - φ (idx N e corner z) ≤ (t (idx N e corner z) (idx N e corner z') : ℤ) :=
    fun z z' hz hz' => hs.1 _ ((active_iff hw _).2 ⟨z, hz, rfl⟩) _ ((active_iff hw _).2 ⟨z', hz', rfl⟩)
  have same : ∀ z z', R.Corner z → R.Corner z' → N.toRot.dual.tail z = N.toRot.dual.tail z' →
      φ (idx N e corner z') ≤ φ (idx N e corner z) := by
    intro z z' hz hz' he
    have h := (hh z z' hz hz').trans (ht z z' hz hz').2
    rw [he, (R.distOK hL (C := C) (fun d _ => hC d)).zero _ (R.corner_portal hz')] at h
    omega
  obtain ⟨cor, hcor⟩ := R.exists_cor
  let g := fun u => φ (idx N e corner (cor u))
  have hg : Agrees R e φ g := by
    intro z hz
    obtain ⟨hc, he⟩ := hcor _ (R.corner_portal hz)
    exact le_antisymm (same _ _ hc hz he) (same _ _ hz hc he.symm)
  refine ⟨g, ⟨?_, ?_⟩, hg⟩
  · intro u hu v hv
    obtain ⟨x, y, hx, hy, rfl, rfl, hxy⟩ := cornerB_mem e t hu hv
    rw [hxy, ← hg x hx, ← hg y hy]
    exact hh _ _ hx hy
  · have hedge : ∀ k, k < R.L →
        g (N.toRot.dual.tail (R.a k).symm) - g (N.toRot.dual.tail (R.a k)) ≤ 9 * C (R.a k) + J ∧
        g (N.toRot.dual.tail (R.a k)) - g (N.toRot.dual.tail (R.a k).symm) ≤ 9 * C (R.a k).symm - J := by
      intro k hk
      have h := hs.2 _ _ _ _ ((hw _ _ _ _).2 ⟨k, hk, rfl, rfl, rfl, rfl⟩)
      rw [hg _ ⟨k, hk, Or.inl rfl⟩, hg _ ⟨k, hk, Or.inr rfl⟩, Net.tail_rot_symm] at h
      exact h
    intro d hd
    change g (N.toRot.dual.tail d.symm) - g (N.toRot.dual.tail d) ≤ 9 * C d - R.sig d * J
    obtain ⟨k, hk, rfl | rfl⟩ := R.sig_ne_zero (x := d) hd
    · rw [R.sig_a hk, neg_one_mul, sub_neg_eq_add]
      exact (hedge k hk).1
    · rw [R.sig_a_symm hk, one_mul, SimpleGraph.Dart.symm_symm]
      exact (hedge k hk).2

theorem best_exists (hL : 1 ≤ R.L) (hC : ∀ d, 0 ≤ C d) (hw : Encodes R e C m w)
    (ht : Bounds R e C t) (hs : R.plane.Sys R.portals C (R.cornerB e t) J ψ)
    (hmax : ∀ J', (∃ ψ', R.plane.Sys R.portals C (R.cornerB e t) J' ψ') → J' ≤ J) :
    ∃ p, Best m w t p := by
  obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image R.portals ψ (R.portals_nonempty hL)
  obtain ⟨f, hf, he⟩ := to_words hw hs
  let g := fun a => f a - ψ u
  have hg : System m w t J g := by
    constructor
    · intro a ha b hb
      unfold g
      rw [sub_sub_sub_cancel_right]
      exact hf.1 a ha b hb
    · intro a b c d hl
      unfold g
      rw [sub_sub_sub_cancel_right, sub_sub_sub_cancel_right]
      exact hf.2 a b c d hl
  refine ⟨(g, J), hg, ?_, ?_, ?_⟩
  · intro J' f' hf'
    obtain ⟨ψ', hψ', -⟩ := to_faces hL hC hw ht hf'
    exact hmax J' ⟨ψ', hψ'⟩
  · intro a ha
    obtain ⟨x, hx, rfl⟩ := (active_iff hw a).1 ha
    change 0 ≤ f (idx N e corner x) - ψ u
    rw [he x hx]
    exact sub_nonneg.mpr (hmin _ (R.corner_portal hx))
  · obtain ⟨x, hx, hxu⟩ := R.portal_corner hu
    refine ⟨idx N e corner x, (active_iff hw _).2 ⟨x, hx, rfl⟩, ?_⟩
    change f (idx N e corner x) - ψ u = 0
    rw [he x hx, hxu, sub_self]

theorem words_encode (Q : SPath (dualNet N e)) (hC : ∀ d, 0 ≤ C d)
    (hmem : ∀ z, R.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner z)
    (hid : ∀ j, j ≤ Q.m → (w j).1 = Q.s j)
    (ha : ∀ j, j ≤ Q.m → ∀ k, k < R.L → Q.s j = idx N e corner (R.a k) →
      (w j).2.1 = some (idx N e corner (N.rotPerm.symm (R.a k)), (C (R.a k)).toNat))
    (ha' : ∀ j, j ≤ Q.m → (w j).2.1.isSome → ∃ k, k < R.L ∧ Q.s j = idx N e corner (R.a k))
    (hb : ∀ j, j ≤ Q.m → ∀ k, k < R.L → Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) →
      (w j).2.2 = some (C (R.a k).symm).toNat) :
    Encodes R e C Q.m w := by
  intro a b c d
  constructor
  · rintro ⟨j, i, x, y, hj, hi, rfl, rfl, hx, hy, rfl, rfl⟩
    obtain ⟨k, hk, hjk⟩ := ha' j hj (by simp [hx])
    have hpair := Option.some.inj (hx.symm.trans (ha j hj k hk hjk))
    have hb' : (w i).1 = idx N e corner (N.rotPerm.symm (R.a k)) := congrArg Prod.fst hpair
    have hex : x = (C (R.a k)).toNat := congrArg Prod.snd hpair
    have hey := Option.some.inj (hy.symm.trans (hb i hi k hk ((hid i hi).symm.trans hb')))
    refine ⟨k, hk, (hid j hj).trans hjk, hb', ?_, ?_⟩
    · rw [hex, Int.toNat_of_nonneg (hC _)]
    · rw [hey, Int.toNat_of_nonneg (hC _)]
  · rintro ⟨k, hk, rfl, rfl, rfl, rfl⟩
    obtain ⟨j, hj, hjk⟩ := hmem _ ⟨k, hk, Or.inl rfl⟩
    obtain ⟨i, hi, hik⟩ := hmem _ ⟨k, hk, Or.inr rfl⟩
    exact ⟨j, i, _, _, hj, hi, (hid j hj).trans hjk, (hid i hi).trans hik,
      ha j hj k hk hjk, hb i hi k hk hik, (Int.toNat_of_nonneg (hC _)).symm,
      (Int.toNat_of_nonneg (hC _)).symm⟩

end PortalRoot

open PortalRoot

/-- **The root solves the portal system** from the words of the path and the table of values. -/
theorem rootSolve (n : ℕ) :
    ∃ solve : ℕ → (ℕ → RootWord n) → (Fin n → Fin n → ℕ) → (Fin n → ℕ) × ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : Net V) (e : V × V × Kind ≃ Fin n) (R : N.RPath),
        N.toRot.Planar → N.toRot.Connected → ∀ _hL : 1 ≤ R.L,
        ∀ (Q : SPath (dualNet N e)) (C : N.G.Dart → ℤ) (w : ℕ → RootWord n) (tab : Fin n → Fin n → ℕ),
          (∀ d, 0 ≤ C d) →
          (∀ z, R.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx N e corner z) →
          (∀ j, j ≤ Q.m → (w j).1 = Q.s j) →
          (∀ j, j ≤ Q.m → ∀ k, k < R.L → Q.s j = idx N e corner (R.a k) →
            (w j).2.1 = some (idx N e corner (N.rotPerm.symm (R.a k)), (C (R.a k)).toNat)) →
          (∀ j, j ≤ Q.m → (w j).2.1.isSome → ∃ k, k < R.L ∧ Q.s j = idx N e corner (R.a k)) →
          (∀ j, j ≤ Q.m → ∀ k, k < R.L → Q.s j = idx N e corner (N.rotPerm.symm (R.a k)) →
            (w j).2.2 = some (C (R.a k).symm).toNat) →
          (∀ j, j ≤ Q.m → (w j).2.2.isSome →
            ∃ k, k < R.L ∧ Q.s j = idx N e corner (N.rotPerm.symm (R.a k))) →
          (∀ z z', R.Corner z → R.Corner z' →
            36 * R.plane.least C (N.toRot.dual.tail z) (N.toRot.dual.tail z') ≤
                5 * (tab (idx N e corner z) (idx N e corner z') : ℤ) ∧
              (tab (idx N e corner z) (idx N e corner z') : ℤ) ≤
                9 * R.plane.least C (N.toRot.dual.tail z) (N.toRot.dual.tail z')) →
          (∀ u ∈ R.portals, ∀ v ∈ R.portals, 36 * R.plane.least C u v ≤ 5 * R.cornerB e tab u v ∧
              R.cornerB e tab u v ≤ 9 * R.plane.least C u v) ∧
          ∃ (ψ : N.toRot.dual.Vertex → ℤ) (J : ℤ),
            R.plane.Sys R.portals C (R.cornerB e tab) J ψ ∧
            (∀ J', (∃ ψ', R.plane.Sys R.portals C (R.cornerB e tab) J' ψ') → J' ≤ J) ∧
            (∀ p ∈ R.portals, 0 ≤ ψ p ∧ ψ p ≤ 9 * (N.capM (Net.natG C) : ℤ)) ∧
            0 ≤ J ∧ J ≤ 18 * (N.capM (Net.natG C) : ℤ) ∧
            (∀ z, R.Corner z → (solve Q.m w tab).1 (idx N e corner z) = (ψ (N.toRot.dual.tail z)).toNat) ∧
            (solve Q.m w tab).2 = J.toNat := by
  classical
  refine ⟨PortalRoot.solve, ?_⟩
  intro V _ _ N e R hpl hcon hL Q C w tab hC hmem hid ha ha' hb _hb' htab
  have hw : Encodes R e C Q.m w := words_encode Q hC hmem hid ha ha' hb
  have ht : Bounds R e C tab := htab
  have hB := face_bounds ht
  refine ⟨hB, ?_⟩
  obtain ⟨lam, Z, z, hfeas, hZ, hσ, hcost, -⟩ := R.exists_cut hpl hcon hL hC
  obtain ⟨hs, hmax, -⟩ := R.plane.pick_ok R.portals (R.portals_nonempty hL) R.hRP (R.gamma_join hL)
    hZ hσ hC hB
  have hex := best_exists hL hC hw ht hs hmax
  let p := PortalRoot.pick Q.m w tab
  have hbest : Best Q.m w tab p := by
    have he : p = hex.choose := dif_pos hex
    rw [he]
    exact hex.choose_spec
  obtain ⟨ψ, hψ, heq⟩ := to_faces hL hC hw ht hbest.1
  have htop : ∀ J', (∃ ψ', R.plane.Sys R.portals C (R.cornerB e tab) J' ψ') → J' ≤ p.2 := by
    rintro J' ⟨ψ', hψ'⟩
    obtain ⟨φ, hφ, -⟩ := to_words hw hψ'
    exact hbest.2.1 J' φ hφ
  refine ⟨ψ, p.2, hψ, htop, ?_, ?_, ?_, fun z hz => congrArg Int.toNat (heq z hz), rfl⟩
  · obtain ⟨a, ha₀, hz₀⟩ := hbest.2.2.2
    obtain ⟨x, hx, rfl⟩ := (active_iff hw a).1 ha₀
    have hx₀ := (heq x hx).symm.trans hz₀
    intro v hv
    obtain ⟨y, hy, rfl⟩ := R.portal_corner hv
    constructor
    · rw [← heq y hy]
      exact hbest.2.2.1 _ ((active_iff hw _).2 ⟨y, hy, rfl⟩)
    · have h₁ := R.plane.sys_offset_le hψ (fun u hu v hv => (hB u hu v hv).2)
        (R.corner_portal hx) hx₀ hv
      have h₂ := (R.least_bounds hL (Net.natG C) (R.corner_portal hx) hv).2
      rw [Net.costZ_natG hC] at h₂
      linarith
  · apply htop 0
    refine ⟨fun _ => 0, fun u hu v hv => ?_, fun d _ => ?_⟩
    · have h₁ := (hB u hu v hv).1
      have h₂ := R.plane.least_nonneg C u v
      show (0 : ℤ) - 0 ≤ R.cornerB e tab u v
      omega
    · show (0 : ℤ) - 0 ≤ 9 * C d - R.plane.σ d * 0
      linarith [hC d]
  · have h₁ := R.plane.sys_le_cut R.portals (R.portals_nonempty hL) R.hRP (R.gamma_join hL)
      hZ hσ hC (fun u hu v hv => (hB u hu v hv).2) hψ
    rw [hcost] at h₁
    have h₂ := R.feas_le_sum hpl hcon hL hC hfeas
    have h₃ := Net.capM_natG hC
    have h₄ := Int.natCast_nonneg (N.capM (Net.natG C))
    linarith

/-! ### Lemma 5: one pass -/

/-- `portalBounds_path`, with the portal corners on `Q` (a conjunct of its proof). -/
private theorem tri_corner_path (e : Fin 3 × Fin 3 × Kind ≃ Fin 45) :
    ∃ Q : SPath (dualNet triNet e), ∀ z, triPath.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx triNet e corner z := by
  obtain ⟨Q, -, -, -, hmem⟩ := triPath.exists_spath (by decide) e
  refine ⟨Q, ?_⟩
  rintro z ⟨k, hk, rfl | rfl⟩
  exacts [(hmem k hk).1, (hmem k hk).2]


namespace PortalRoot

noncomputable def triIds : Fin 3 × Fin 3 × Kind ≃ Fin 45 :=
  Fintype.equivFinOfCardEq (by simp [Kind.card_eq])

def TriWords (Q : SPath (dualNet triNet triIds)) (w : ℕ → RootWord 45) : Prop :=
  (∀ j, j ≤ Q.m → (w j).1 = Q.s j) ∧
  (∀ j, j ≤ Q.m → ∀ k, k < triPath.L → Q.s j = idx triNet triIds corner (triPath.a k) →
    (w j).2.1 = some (idx triNet triIds corner (triNet.rotPerm.symm (triPath.a k)), 3)) ∧
  (∀ j, j ≤ Q.m → (w j).2.1.isSome → ∃ k, k < triPath.L ∧ Q.s j = idx triNet triIds corner (triPath.a k)) ∧
  (∀ j, j ≤ Q.m → ∀ k, k < triPath.L → Q.s j = idx triNet triIds corner (triNet.rotPerm.symm (triPath.a k)) →
    (w j).2.2 = some 3) ∧
  (∀ j, j ≤ Q.m → (w j).2.2.isSome →
    ∃ k, k < triPath.L ∧ Q.s j = idx triNet triIds corner (triNet.rotPerm.symm (triPath.a k)))

theorem tri_words (Q : SPath (dualNet triNet triIds)) : ∃ w, TriWords Q w := by
  classical
  let A := fun j => ∃ k, k < triPath.L ∧ Q.s j = idx triNet triIds corner (triPath.a k)
  let B := fun j => ∃ k, k < triPath.L ∧ Q.s j = idx triNet triIds corner (triNet.rotPerm.symm (triPath.a k))
  let a : ℕ → Option (Fin 45 × ℕ) := fun j =>
    if h : A j then some (idx triNet triIds corner (triNet.rotPerm.symm (triPath.a h.choose)), 3) else none
  let b : ℕ → Option ℕ := fun j => if B j then some 3 else none
  refine ⟨fun j => (Q.s j, a j, b j), fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
  · intro j _ k hk he
    have h : A j := ⟨k, hk, he⟩
    have heq : triPath.a h.choose = triPath.a k :=
      (Net.corner_injective (N := triNet) triIds) (h.choose_spec.2.symm.trans he)
    change a j = some _
    unfold a
    rw [dif_pos h, heq]
  · intro j _ hj
    change (a j).isSome = true at hj
    by_contra hn
    simp [a, show ¬ A j from hn] at hj
  · intro j _ k hk he
    change b j = some 3
    exact if_pos (show B j from ⟨k, hk, he⟩)
  · intro j _ hj
    change (b j).isSome = true at hj
    by_contra hn
    simp [b, show ¬ B j from hn] at hj

theorem tri_table :
    ∃ t, Bounds triPath triIds (fun _ => 3) t ∧
      ∀ u ∈ triPath.portals, ∀ v ∈ triPath.portals,
        triPath.cornerB triIds t u v = 9 * triPath.plane.least (fun _ => 3) u v := by
  let dec := Function.extend (idx triNet triIds corner) id (fun _ => tri01)
  let face := fun a => triNet.toRot.dual.tail (dec a)
  let t := fun a b => (9 * triPath.plane.least (fun _ => 3) (face a) (face b)).toNat
  have hf : ∀ z, face (idx triNet triIds corner z) = triNet.toRot.dual.tail z := by
    intro z
    have he : dec (idx triNet triIds corner z) = z :=
      (Net.corner_injective (N := triNet) triIds).extend_apply id (fun _ => tri01) z
    exact congrArg triNet.toRot.dual.tail he
  have ht : ∀ z z', (t (idx triNet triIds corner z) (idx triNet triIds corner z') : ℤ) =
      9 * triPath.plane.least (fun _ => 3) (triNet.toRot.dual.tail z) (triNet.toRot.dual.tail z') := by
    intro z z'
    unfold t
    rw [hf, hf, Int.toNat_of_nonneg (mul_nonneg (by norm_num : (0 : ℤ) ≤ 9)
      (triPath.plane.least_nonneg (fun _ => 3) (triNet.toRot.dual.tail z) (triNet.toRot.dual.tail z')))]
  refine ⟨t, fun z z' _ _ => ?_, fun u hu v hv => ?_⟩
  · rw [ht]
    have := triPath.plane.least_nonneg (fun _ => 3) (triNet.toRot.dual.tail z) (triNet.toRot.dual.tail z')
    constructor <;> linarith
  · obtain ⟨x, y, -, -, rfl, rfl, he⟩ := cornerB_mem triIds t hu hv
    exact he.trans (ht x y)

theorem tri_value {t : Fin 45 → Fin 45 → ℕ}
    (ht : ∀ u ∈ triPath.portals, ∀ v ∈ triPath.portals,
      triPath.cornerB triIds t u v = 9 * triPath.plane.least (fun _ => 3) u v)
    {ψ : triNet.toRot.dual.Vertex → ℤ} {J : ℤ}
    (hs : triPath.plane.Sys triPath.portals (fun _ => 3) (triPath.cornerB triIds t) J ψ)
    (hm : ∀ j, (∃ f, triPath.plane.Sys triPath.portals (fun _ => 3) (triPath.cornerB triIds t) j f) → j ≤ J) :
    J = 54 := by
  have hL : 1 ≤ triPath.L := by decide
  have hc : ∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3 := triPath_exactPass.1
  apply le_antisymm
  · have h := triPath.plane.sys_le_cut triPath.portals (triPath.portals_nonempty hL) triPath.hRP
      (triPath.gamma_join hL) tri_cut.1 tri_cut.2.1 (X := fun _ => 3) hc
      (fun u hu v hv => (ht u hu v hv).le) hs
    rw [tri_cut.2.2] at h
    omega
  · obtain ⟨f, hf⟩ := tri_feas
    refine hm 54 ⟨fun u => 9 * f u, fun u hu v hv => ?_, fun d _ => ?_⟩
    · obtain ⟨P, hP, hσ, hcost⟩ := (triPath.distOK hL (C := fun _ => 3) (fun d _ => hc d)).path u hu v hv
      have h := triPath.plane.chain_le f (fun _ => 3) P u v hP fun d hd => by
        have h := hf d
        rw [hσ d hd, zero_mul, sub_zero] at h
        exact h
      rw [hcost] at h
      rw [ht u hu v hv]
      linarith
    · have h := hf d
      change 9 * f (triPath.plane.lft d) - 9 * f (triPath.plane.rgt d) ≤ 9 * 3 - triPath.plane.σ d * 54
      linarith

end PortalRoot

/-- On the triangle with capacities three and the exact table, the root returns value 54. -/
theorem rootSolve_nonvacuous :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ 1 ≤ triPath.L ∧ (∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧
    (∑ _d : triNet.G.Dart, (3 : ℤ).toNat) = 18 ∧
    ∃ (Q : SPath (dualNet triNet triIds)) (w : ℕ → RootWord 45) (t : Fin 45 → Fin 45 → ℕ),
      (∀ z, triPath.Corner z → ∃ j, j ≤ Q.m ∧ Q.s j = idx triNet triIds corner z) ∧
      TriWords Q w ∧ Bounds triPath triIds (fun _ => 3) t ∧
      (∃ ψ, triPath.plane.Sys triPath.portals (fun _ => 3) (triPath.cornerB triIds t) 54 ψ) ∧
      ((rootSolve 45).choose Q.m w t).2 = 54 := by
  obtain ⟨Q, hmem⟩ := tri_corner_path triIds
  obtain ⟨w, hw⟩ := tri_words Q
  obtain ⟨t, ht, he⟩ := tri_table
  have hL : 1 ≤ triPath.L := by decide
  refine ⟨triNet_planar, triNet_connected, hL, triPath_exactPass.1, triPath_step3_size.2.1,
    Q, w, t, hmem, hw, ht, ?_⟩
  obtain ⟨hi, ha, ha', hb, hb'⟩ := hw
  obtain ⟨-, ψ, J, hs, hm, -, -, -, -, hout⟩ := (rootSolve 45).choose_spec
    triNet triIds triPath triNet_planar triNet_connected hL Q (fun _ => 3) w t
    triPath_exactPass.1 hmem hi ha ha' hb hb' ht
  have hJ := tri_value he hs hm
  rw [hJ] at hs hout
  exact ⟨⟨ψ, hs⟩, hout⟩

open Classical in
/-- Triangle offsets 5 and 40 give distance 32 at the corner of the dart from 0 to 2. -/
theorem exactPass_corners_nonvacuous :
    triNet.toRot.Planar ∧ triNet.toRot.Connected ∧ (∀ v, ∃ u, triNet.G.Adj v u) ∧ triNet.DiamLE 2 ∧
    1 ≤ triPath.L ∧ (∀ _d : triNet.G.Dart, (0 : ℤ) ≤ 3) ∧
    (∑ _d : triNet.G.Dart, (3 : ℤ).toNat) = 18 ∧
    triNet.capM (Net.natG fun _ : triNet.G.Dart => 9 * 3) ≤ (45 + 2) ^ 4 ∧
    ∃ ψ : triNet.toRot.dual.Vertex → ℤ,
      (∀ p ∈ triPath.portals, 0 ≤ ψ p ∧ ψ p ≤ (((45 + 2) ^ 4 : ℕ) : ℤ)) ∧
      fill triPath.portals (triPath.portals_nonempty (by decide)) ψ
        (fun u v => 9 * triPath.plane.least (fun _ => 3) u v) (triNet.toRot.dual.tail tri02) = 32 ∧
      (dualNet triNet triIds).dsrcTop (triPath.exactLen triIds (fun _ => 3)) (triPath.cornerOff triIds ψ)
        (idx triNet triIds corner tri02) = 32 ∧
      ∀ hE : ExactSsspBound, ∃ (C c : ℕ) (σ : Type)
          (A : Algorithm (Fin 45) (OracleIn (Fin 45)) σ (C * logN 45 ^ c))
          (out : Fin 45 → σ → ℕ∞ × Option (Fin 45)),
        (((out (idx triNet triIds corner tri02) (A.run (dualNet triNet triIds).G
          ((dualNet triNet triIds).oracleIn (triPath.exactLen triIds (fun _ => 3)) (triPath.cornerOff triIds ψ))
          (C * logN 45 ^ c * (5 * 2 + 6)) (idx triNet triIds corner tri02))).1 : ℕ∞) : ℝ≥0∞) = 32 := by
  obtain ⟨hpl, hcon, hi, hd, hL, -⟩ := triPath_wire triIds
  obtain ⟨hc, hsize, hψ, -, hfill⟩ := triPath_exactPass
  let ψ := fun p : triNet.toRot.dual.Vertex => if p = triNet.toRot.dual.tail tri01 then (5 : ℤ) else 40
  refine ⟨hpl, hcon, hi, hd, hL, hc, triPath_step3_size.2.1, hsize, ψ, hψ, hfill, ?_, ?_⟩
  · rw [(triPath.fill_cornerOff hL hcon (X := fun _ => 3) hc triIds (ψ := ψ)
      (fun p hp => (hψ p hp).1) tri02).1, hfill]
    norm_num
  · intro hE
    obtain ⟨C, c, h⟩ := exactPass_corners hE 4
    obtain ⟨σ, A, out, hA⟩ := h 45 2 (by decide)
    refine ⟨C, c, σ, A, out, ?_⟩
    rw [(hA triNet triIds triPath hpl hcon hi hd hL (fun _ => 3) ψ hc hsize hψ tri02).1, hfill]
    norm_num


end SsspFlow.Congest
