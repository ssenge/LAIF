import Mathlib
import CycA
import U12A1_Defs
import U12A3_Hyp
import U12A3_Sub
import U12A3_Rank

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-!
# Invariance of canonical chains, the first term, and the Gaussian mass bound

Pointwise versions (hypotheses at the single lattice `L`) of the statements proved in
`U12A3_Main`.
-/

open CycA Polynomial

namespace U12A3
open U12A1

variable {L : EucLat} {c k : ℕ}

/-- `ζ` is bijective. -/
theorem zeta_bijective (M : ModLat L c k) : Function.Bijective M.ζ := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · have h0 : Module.finrank ℤ L.Λ = 0 := by rw [M.rank]; simp
    haveI : Subsingleton L.Λ := Module.finrank_zero_iff.1 h0
    exact ⟨fun x y _ => Subsingleton.elim _ _, fun y => ⟨y, Subsingleton.elim _ _⟩⟩
  · have hdvd := cyclotomic.dvd_X_pow_sub_one c ℤ
    obtain ⟨q, hq⟩ := hdvd
    have h1 : M.ζ ^ c = 1 := by
      have := congrArg (aeval M.ζ) hq
      simp only [map_sub, map_pow, aeval_X, map_one, map_mul, M.root, zero_mul] at this
      exact sub_eq_zero.1 this
    have hu : IsUnit M.ζ := by
      have h2 : M.ζ * M.ζ ^ (c - 1) = 1 := by
        rw [← pow_succ', Nat.sub_add_cancel hc, h1]
      have h3 : M.ζ ^ (c - 1) * M.ζ = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hc, h1]
      exact ⟨⟨_, _, h2, h3⟩, rfl⟩
    exact (Module.End.isUnit_iff M.ζ).1 hu

/-- `ζ` as a linear automorphism of `L`. -/
noncomputable def zetaEquiv (M : ModLat L c k) : L.Λ ≃ₗ[ℤ] L.Λ :=
  LinearEquiv.ofBijective M.ζ (zeta_bijective M)

theorem zetaEquiv_apply (M : ModLat L c k) (x : L.Λ) : zetaEquiv M x = M.ζ x := rfl

/-- Terms of a canonical chain are `ζ`-stable (for the literal form of the hypothesis). -/
theorem chain_zeta_stable_lit (hiso : CanonIsoAt L) (M : ModLat L c k) (C : Chain L)
    (hC : IsCanonChain L C) (i : ℕ) : (C.X i).map M.ζ = C.X i :=
  hiso C hC (zetaEquiv M) (fun x y => M.iso x y) i

/-- The terms `C.X i` with `i ≤ C.s` of a canonical chain are `ζ`-stable. -/
theorem chain_zeta_stable_at (hiso : CanonIsoLeAt L) (M : ModLat L c k) (C : Chain L)
    (hC : IsCanonChain L C) (i : ℕ) (hi : i ≤ C.s) : (C.X i).map M.ζ = C.X i :=
  hiso C hC (zetaEquiv M) (fun x y => M.iso x y) i hi

/-- A primitive sublattice of full rank is the whole lattice. -/
theorem eq_top_of_prim (W : Submodule ℤ L.Λ) (hp : IsPrim W) (hr : rkL L W = rkL L ⊤) :
    W = ⊤ := by
  have hq := W.finrank_quotient_add_finrank
  have h0 : Module.finrank ℤ (L.Λ ⧸ W) = 0 := by
    have : rkL L ⊤ = Module.finrank ℤ L.Λ := rkL_top L
    simp only [rkL] at hr this
    omega
  have htors := (Module.finrank_eq_zero_iff_isTorsion).1 h0
  rw [eq_top_iff]
  intro x _
  obtain ⟨⟨a, ha⟩, hax⟩ := @htors (W.mkQ x)
  have ha0 : a ≠ 0 := nonZeroDivisors.ne_zero ha
  apply hp x
  refine ⟨a.natAbs, Int.natAbs_pos.2 ha0, ?_⟩
  have hmem : a • x ∈ W := by
    have : a • W.mkQ x = 0 := hax
    rw [← map_zsmul] at this
    exact (Submodule.Quotient.mk_eq_zero W).1 this
  rcases Int.natAbs_eq a with h | h
  · have : a.natAbs • x = a • x := by
      rw [← natCast_zsmul, ← h]
    rw [this]; exact hmem
  · have : a.natAbs • x = -(a • x) := by
      rw [← natCast_zsmul]
      conv_rhs => rw [h]
      simp
    rw [this]; exact W.neg_mem hmem

theorem isPrim_top : IsPrim (⊤ : Submodule ℤ L.Λ) := fun _ _ => Submodule.mem_top

theorem rkL_pos_of_ne_bot (W : Submodule ℤ L.Λ) (hW : W ≠ ⊥) : 0 < rkL L W := by
  haveI : Nontrivial W := Submodule.nontrivial_iff_ne_bot.2 hW
  exact Module.finrank_pos

theorem rkL_mono {W V : Submodule ℤ L.Λ} (h : W ≤ V) : rkL L W ≤ rkL L V := by
  have := Submodule.finrank_mono h
  exact this

theorem bot_ne_top_of_rank (M : ModLat L c k) (hk : 0 < k) (hc : 0 < c) :
    (⊥ : Submodule ℤ L.Λ) ≠ ⊤ := by
  intro h
  have h1 : rkL L ⊤ = 0 := by rw [← h, rkL_bot]
  rw [rkL_top, M.rank] at h1
  exact absurd h1 (Nat.mul_ne_zero hk.ne' (Nat.totient_pos.2 hc).ne')

/-- A canonical chain and its first term. -/
theorem first_term (hiso : CanonIsoLeAt L) (hfirst : CanonFirstAt L) (hex : CanonExistsAt L)
    (M : ModLat L c k) (hne : (⊥ : Submodule ℤ L.Λ) ≠ ⊤) :
    ∃ C : Chain L, IsCanonChain L C ∧ 0 < C.s ∧ ⊥ < C.X 1 ∧ IsPrim (C.X 1) ∧
      (C.X 1).map M.ζ = C.X 1 ∧ ndmin L = nd L (C.X 1) := by
  obtain ⟨C, hC⟩ := hex
  obtain ⟨h0, hs, hmid, hinc⟩ := id hC
  have hspos : 0 < C.s := by
    rcases Nat.eq_zero_or_pos C.s with h | h
    · exfalso; apply hne; rw [← h0, ← hs, h]
    · exact h
  obtain ⟨hlt, hprim, -⟩ := hmid 0 hspos
  refine ⟨C, hC, hspos, ?_, ?_, chain_zeta_stable_at hiso M C hC 1 hspos,
    ?_⟩
  · rw [h0] at hlt; exact hlt
  · rcases Nat.lt_or_ge 1 C.s with h | h
    · exact (hmid 1 h).2.1
    · have : C.s = 1 := by omega
      rw [← this, hs]; exact isPrim_top
  · rw [hfirst C hC hspos, ndQ_bot]

/-- A module lattice of rank one and conductor `c ≥ 1` is semistable: `ndmin L = nd L ⊤`. -/
theorem semistable_rank1_at (hiso : CanonIsoLeAt L) (hfirst : CanonFirstAt L)
    (hex : CanonExistsAt L) (M : ModLat L c 1) (hc : 1 ≤ c) : ndmin L = nd L ⊤ := by
  have hne := bot_ne_top_of_rank M Nat.one_pos hc
  obtain ⟨C, hC, hs, hlt, hprim, hst, hnd⟩ := first_term hiso hfirst hex M hne
  have hbot : C.X 1 ≠ ⊥ := ne_of_gt hlt
  have hdvd : Nat.totient c ∣ rkL L (C.X 1) := rank_dvd_core M (C.X 1) (le_of_eq hst)
  have hpos := rkL_pos_of_ne_bot (C.X 1) hbot
  have hge : Nat.totient c ≤ rkL L (C.X 1) := Nat.le_of_dvd hpos hdvd
  have hle : rkL L (C.X 1) ≤ rkL L ⊤ := rkL_mono le_top
  have htop : rkL L ⊤ = Nat.totient c := by rw [rkL_top, M.rank, one_mul]
  have heq : C.X 1 = ⊤ := eq_top_of_prim _ hprim (by omega)
  rw [hnd, heq]

/-- The first term of the canonical filtration is a nonzero `ζ`-stable sublattice of minimal
normalized determinant, of rank divisible by `φ(c)`. -/
theorem exists_stable_min_at (hiso : CanonIsoLeAt L) (hfirst : CanonFirstAt L)
    (hex : CanonExistsAt L) (M : ModLat L c k) (hne : (⊥ : Submodule ℤ L.Λ) ≠ ⊤) :
    ∃ W : Submodule ℤ L.Λ, W ≠ ⊥ ∧ W.map M.ζ = W ∧ nd L W = ndmin L ∧
      Nat.totient c ∣ rkL L W := by
  obtain ⟨C, hC, hs, hlt, hprim, hst, hnd⟩ := first_term hiso hfirst hex M hne
  exact ⟨C.X 1, ne_of_gt hlt, hst, hnd.symm, rank_dvd_core M (C.X 1) (le_of_eq hst)⟩

/-- Lower bound for the Gaussian mass of `L` from the sublattice `W`:
`ρ_s(L) ≥ s^rk(W) / sqrt(det W)` for every `s > 0`. -/
def PoissonLowerSub (L : EucLat) (W : Submodule ℤ L.Λ) : Prop :=
  ∀ s : ℝ, 0 < s → ENNReal.ofReal (s ^ rkL L W / Real.sqrt (detSq L W)) ≤ rho L s ⊤

theorem poissonLowerSub_of_at (W : Submodule ℤ L.Λ) (hP : PoissonLowerAt (subEuc L W)) :
    PoissonLowerSub L W := by
  intro s hs
  have h := hP s hs
  rw [rkL_subEuc, detSq_subEuc] at h
  exact le_trans h (rho_subEuc_le L W s)

theorem poissonLowerSub_top (hP : PoissonLowerAt L) : PoissonLowerSub L ⊤ :=
  fun s hs => hP s hs

/-- Gaussian mass bound from a lower bound for one sublattice. -/
theorem lemma124_core (W : Submodule ℤ L.Λ) (hW : W ≠ ⊥) (hnd : nd L W = ndmin L)
    (hrk : Nat.totient c ≤ rkL L W) (hP : PoissonLowerSub L W) :
    ENNReal.ofReal ((nd L ⊤ / ndmin L) ^ Nat.totient c) ≤ rho L (nd L ⊤) ⊤ := by
  have hm : 0 < ndmin L := hnd ▸ nd_pos L W
  have hT : (⊤ : Submodule ℤ L.Λ) ≠ ⊥ := fun h => hW (le_bot_iff.1 (h ▸ le_top))
  have hlam : ndmin L ≤ nd L ⊤ := ndmin_le_nd L ⊤ hT
  have hlpos : 0 < nd L ⊤ := nd_pos L ⊤
  have h1 : 1 ≤ nd L ⊤ / ndmin L := (one_le_div hm).2 hlam
  have hr : 0 < rkL L W := rkL_pos_of_ne_bot W hW
  have hP' := hP (nd L ⊤) hlpos
  have hsq : Real.sqrt (detSq L W) = nd L W ^ rkL L W := by
    rw [nd, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (detSq_pos L W).le]
    congr 1
    field_simp
  rw [hsq, hnd, ← div_pow] at hP'
  exact le_trans (ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ h1 hrk)) hP'

end U12A3
