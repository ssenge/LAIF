import Mathlib
import CycB
import U12XI_Interface
open CycB

/-!
# Lemmas 5 and 6(c) from the slope interface

The hypotheses `hex`, `hzero`, `hmap`, `h6b` of `CycB.lemma5` and `CycB.lemma6c` are derived from
[1, Lemma 10.6] (`Slope106`), [1, Theorem 10.7] (`Thm107`), degree additivity (`DegAdd`) and the norm
bound for the restriction map.
-/

section
variable {O V : Type*} (F : Type*) [CommRing O] [Field F] [Algebra O F] [AddCommGroup V]
  [Module O V] [Module F V] [IsScalarTower O F V]

/-- A saturated nonzero submodule of a rank-two lattice that is not the whole lattice is a line. -/
theorem isLine_of_sat_ne_top (M N : Submodule O V) (hN : N ≤ M) (hsat : Saturated F M N)
    (hne : N ≠ ⊥) (hM2 : Module.finrank F (Submodule.span F (M : Set V)) = 2) (hNM : N ≠ M) :
    IsLine F (N : Set V) := by
  have hfin : Module.Finite F (Submodule.span F (M : Set V)) :=
    Module.finite_of_finrank_pos (by omega)
  have hle : Submodule.span F (N : Set V) ≤ Submodule.span F (M : Set V) :=
    Submodule.span_mono hN
  have hfinN : Module.Finite F (Submodule.span F (N : Set V)) :=
    Submodule.finiteDimensional_of_le hle
  have h0 : Module.finrank F (Submodule.span F (N : Set V)) ≠ 0 := by
    intro h
    have hb := Submodule.finrank_eq_zero.mp h
    apply hne
    rw [eq_bot_iff]
    intro x hx
    have : x ∈ Submodule.span F (N : Set V) := Submodule.subset_span hx
    rw [hb] at this
    simpa using this
  have hle2 := Submodule.finrank_mono hle
  unfold IsLine
  by_contra h1
  have h2 : Module.finrank F (Submodule.span F (N : Set V)) = 2 := by omega
  have heq : Submodule.span F (N : Set V) = Submodule.span F (M : Set V) :=
    Submodule.eq_of_le_of_finrank_le hle (by omega)
  apply hNM
  apply SetLike.coe_injective
  rw [hsat, heq]
  ext x
  exact ⟨fun hx => hx.1, fun hx => ⟨hx, Submodule.subset_span hx⟩⟩


/-- Existence of a saturated rank-one submodule of positive degree: if `deg M = 0` and some nonzero map
from a semistable lattice of slope `μ1` and norm bound `ρ < μ1` lands in `M`, then `μmax(M) > 0`
by [1, Lemma 10.6], hence a saturated nonzero `N ≤ M` of positive slope exists, and it is a line. -/
theorem exists_pos_line (S : LatSystem O V) (M : Submodule O V) (X1 : AddSubgroup V)
    (h106 : Slope106 F S M) (hM : S.deg (S.sub M) = 0)
    (hM2 : Module.finrank F (Submodule.span F (M : Set V)) = 2)
    (hrk : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) → S.rank (S.sub ℓ) = 1)
    (μ1 ρ : ℝ) (hμ : ρ < μ1) (hss : S.semistable (S.base X1)) (hmu : S.mu (S.base X1) = μ1)
    (hmapM : S.Mapped (S.base X1) (S.sub M) ρ) (hρ : 0 ≤ ρ) :
    ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ Saturated F M ℓ0 ∧ IsLine F (ℓ0 : Set V) ∧ 0 < S.deg (S.sub ℓ0) := by
  have h1 := h106.1 _ ρ hmapM hss
  rw [hmu] at h1
  have hpos : 0 < S.muMax F M := by linarith
  have hne : {x | ∃ N : Submodule O V, N ≤ M ∧ Saturated F M N ∧ N ≠ ⊥ ∧ x = S.mu (S.sub N)}.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    unfold LatSystem.muMax at hpos
    rw [h] at hpos
    simp at hpos
  obtain ⟨x, ⟨N, hNM, hsat, hN0, rfl⟩, hxlt⟩ := exists_lt_of_lt_csSup hne hpos
  have hNM' : N ≠ M := by
    rintro rfl
    unfold LatSystem.mu at hxlt
    rw [hM] at hxlt
    simp at hxlt
  have hline := isLine_of_sat_ne_top F M N hNM hsat hN0 hM2 hNM'
  have hr := hrk N hNM hsat hline
  refine ⟨N, hNM, hsat, hline, ?_⟩
  unfold LatSystem.mu at hxlt
  rw [hr] at hxlt
  simpa using hxlt

/-- **Lemma 5 from the slope interface.** The hypotheses `hex`, `hzero`, `hmap` of `CycB.lemma5` are
consequences of [1, Lemma 10.6], degree additivity and the norm bounds of the restriction maps
(`hmapQ`, `hmapS`, `hmapM`). -/
theorem lemma5_of_slopes (S : LatSystem O V) (M : Submodule O V) (h106 : Slope106 F S M)
    (hadd : DegAdd S) (X1 : AddSubgroup V) (hX1M : (X1 : Set V) ⊆ M) (hX1ne : X1 ≠ ⊥)
    (hM : S.deg (S.sub M) = 0) (hM2 : Module.finrank F (Submodule.span F (M : Set V)) = 2)
    (hrk : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      S.rank (S.sub ℓ) = 1 ∧ S.rank (S.quot M ℓ) = 1)
    (μ1 ρ : ℝ) (hρ : 0 ≤ ρ) (hμ : ρ < μ1) (hss : S.semistable (S.base X1))
    (hmu : S.mu (S.base X1) = μ1)
    (hmapM : S.Mapped (S.base X1) (S.sub M) ρ)
    (hmapQ : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      ¬ (X1 : Set V) ⊆ ℓ → S.Mapped (S.base X1) (S.quot M ℓ) ρ)
    (hmapS : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      (X1 : Set V) ⊆ ℓ → S.Mapped (S.base X1) (S.sub ℓ) ρ) :
    IsLine F (X1 : Set V) ∧
    ∃ ℓ0 : Submodule O V, ℓ0 ≤ M ∧ Saturated F M ℓ0 ∧ IsLine F (ℓ0 : Set V) ∧
      (X1 : Set V) ⊆ ℓ0 ∧ (ℓ0 : Set V) = (M : Set V) ∩ (Submodule.span F (X1 : Set V) : Set V) ∧
      μ1 - ρ ≤ S.deg (S.sub ℓ0) := by
  refine lemma5 F M X1 hX1M hX1ne (fun ℓ => S.deg (S.sub ℓ)) μ1 ρ hμ
    (exists_pos_line F S M X1 h106 hM hM2 (fun ℓ h1 h2 h3 => (hrk ℓ h1 h2 h3).1) μ1 ρ hμ hss hmu
      hmapM hρ) ?_ ?_
  · intro ℓ hℓM hsat hline hn
    have h := h106.2 _ _ ρ (hmapQ ℓ hℓM hsat hline hn) hss (hrk ℓ hℓM hsat hline).2
    rw [hmu] at h
    have hq := hadd M ℓ hℓM
    have : S.mu (S.quot M ℓ) = S.deg (S.quot M ℓ) := by
      unfold LatSystem.mu; rw [(hrk ℓ hℓM hsat hline).2]; simp
    rw [this, hq, hM] at h
    linarith
  · intro ℓ hℓM hsat hline hsub
    have h := h106.2 _ _ ρ (hmapS ℓ hℓM hsat hline hsub) hss (hrk ℓ hℓM hsat hline).1
    rw [hmu] at h
    have : S.mu (S.sub ℓ) = S.deg (S.sub ℓ) := by
      unfold LatSystem.mu; rw [(hrk ℓ hℓM hsat hline).1]; simp
    rw [this] at h
    exact h


/-- Data of the restriction of scalars used in Lemma 6: `μmin(Res ℓ)`, `μmax(Res (M/ℓ))`, the property
"`Res ℓ` is a term of the canonical filtration of `Res M`" and the slopes of the canonical polygon just
before and after the rank of `Res ℓ`. -/
structure ResData (O V : Type*) [CommRing O] [AddCommGroup V] [Module O V] where
  muMinRes : Submodule O V → ℝ
  muMaxResQuot : Submodule O V → ℝ
  isTerm : AddSubgroup V → Prop
  sBefore : AddSubgroup V → ℝ
  sAfter : AddSubgroup V → ℝ

/-- [1, Theorem 10.7] for a rank-one saturated submodule `ℓ` of `M`: if `μmin(Res ℓ) > μmax(Res M/Res ℓ)`
then `Res ℓ` is a term of the canonical filtration, the slope before its rank is at least `μmin(Res ℓ)`
and the slope after is at most `μmax(Res M/Res ℓ)`. -/
def Thm107 (R : ResData O V) (M : Submodule O V) : Prop :=
  ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
    R.muMaxResQuot ℓ < R.muMinRes ℓ →
      R.isTerm ℓ.toAddSubgroup ∧ R.muMinRes ℓ ≤ R.sBefore ℓ.toAddSubgroup ∧
        R.sAfter ℓ.toAddSubgroup ≤ R.muMaxResQuot ℓ

/-- **Lemma 6(c) from the slope interface.** -/
theorem lemma6c_of_slopes (S : LatSystem O V) (R : ResData O V) (M : Submodule O V)
    (h106 : Slope106 F S M)
    (hadd : DegAdd S) (h107 : Thm107 F R M)
    (X1 Y1 : AddSubgroup V) (hX1M : (X1 : Set V) ⊆ M)
    (hX1ne : X1 ≠ ⊥) (W : Set (AddSubgroup V)) (hWchain : IsChain (· ≤ ·) W) (hY1W : Y1 ∈ W)
    (hY1ne : Y1 ≠ ⊥) (hY1min : ∀ T ∈ W, T ≠ ⊥ → Y1 ≤ T)
    (hWall : ∀ T, R.isTerm T → 3 / 8 < R.sBefore T - R.sAfter T → T ∈ W)
    (hM : S.deg (S.sub M) = 0) (hM2 : Module.finrank F (Submodule.span F (M : Set V)) = 2)
    (hrk : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      S.rank (S.sub ℓ) = 1 ∧ S.rank (S.quot M ℓ) = 1)
    (μ1 μY κ lnn lnr : ℝ) (hκ : 0 ≤ κ) (hn : 0 ≤ lnn) (hr : 0 ≤ lnr)
    (hμY : μY ≤ μ1) (hYbig : κ + lnn / 2 + lnr + 1 < μY)
    (hss : S.semistable (S.base X1)) (hmu : S.mu (S.base X1) = μ1)
    (hmapM : S.Mapped (S.base X1) (S.sub M) (lnr / 2))
    (hmapQ : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      ¬ (X1 : Set V) ⊆ ℓ → S.Mapped (S.base X1) (S.quot M ℓ) (lnr / 2))
    (hmapS : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      (X1 : Set V) ⊆ ℓ → S.Mapped (S.base X1) (S.sub ℓ) (lnr / 2))
    (h4c : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      R.muMaxResQuot ℓ ≤ S.deg (S.quot M ℓ) + lnr / 2)
    (h4d : ∀ ℓ : Submodule O V, ℓ ≤ M → Saturated F M ℓ → IsLine F (ℓ : Set V) →
      S.deg (S.sub ℓ) - lnn ≤ R.muMinRes ℓ) :
    ∃ ℓ : Submodule O V, ℓ ≤ M ∧ Saturated F M ℓ ∧ IsLine F (ℓ : Set V) ∧
      (ℓ : Set V) = (M : Set V) ∩ (Submodule.span F (Y1 : Set V) : Set V) ∧ κ < S.deg (S.sub ℓ) := by
  have hμ : lnr / 2 < μ1 := by linarith
  have hex := exists_pos_line F S M X1 h106 hM hM2 (fun ℓ h1 h2 h3 => (hrk ℓ h1 h2 h3).1) μ1
    (lnr / 2) hμ hss hmu hmapM (by linarith)
  have l5 := lemma5_of_slopes F S M h106 hadd X1 hX1M hX1ne hM hM2 hrk μ1 (lnr / 2) (by linarith) hμ
    hss hmu hmapM hmapQ hmapS
  refine lemma6c F M X1 Y1 hX1M hX1ne W hWchain hY1W hY1ne hY1min R.isTerm
    (fun T => R.sBefore T - R.sAfter T) hWall (fun ℓ => S.deg (S.sub ℓ)) μ1 μY κ lnn lnr hκ hn hr hμY
    hYbig hex ?_ ?_ ?_
  · intro ℓ hℓM hsat hline hn'
    have hq := hadd M ℓ hℓM
    have h := (lemma5_of_slopes F S M h106 hadd X1 hX1M hX1ne hM hM2 hrk μ1 (lnr / 2) (by linarith) hμ
      hss hmu hmapM hmapQ hmapS)
    have h1 := h106.2 _ _ (lnr / 2) (hmapQ ℓ hℓM hsat hline hn') hss (hrk ℓ hℓM hsat hline).2
    have : S.mu (S.quot M ℓ) = S.deg (S.quot M ℓ) := by
      unfold LatSystem.mu; rw [(hrk ℓ hℓM hsat hline).2]; simp
    rw [hmu, this, hq, hM] at h1
    linarith
  · intro ℓ hℓM hsat hline hsub
    have h1 := h106.2 _ _ (lnr / 2) (hmapS ℓ hℓM hsat hline hsub) hss (hrk ℓ hℓM hsat hline).1
    have : S.mu (S.sub ℓ) = S.deg (S.sub ℓ) := by
      unfold LatSystem.mu; rw [(hrk ℓ hℓM hsat hline).1]; simp
    rw [hmu, this] at h1
    exact h1
  · intro ℓ hℓM hsat hline hbig
    have hq := hadd M ℓ hℓM
    rw [hM] at hq
    have hc := h4c ℓ hℓM hsat hline
    have hd := h4d ℓ hℓM hsat hline
    obtain ⟨hT, hb, ha⟩ := h107 ℓ hℓM hsat hline (by linarith)
    exact ⟨hT, by linarith⟩

end
