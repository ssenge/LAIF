import Mathlib
import CycA
import U12A1_Defs
import U12Y2_Hyp
import U12Y2_Sub
import U12Y2_Prim
import U12Y2_Chain

/-!
# Rank-one submodules of a module lattice

Module-lattice versions of the facts on canonical filtrations: the ranks of the terms of the
canonical chain of a module lattice are multiples of `φ(c)` increasing by at least `φ(c)`; a
saturated submodule of rank `φ(c)` is semistable; the saturation of `ℤ[ζ] z` is a saturated
rank-one submodule.
-/

open CycA U12A1 Polynomial

namespace U12Y2

/-- A saturated rank-one submodule: `ζ`-stable, primitive, of rank `φ(c)`. -/
def Line {L : EucLat} {c k : ℕ} (M : ModLat L c k) (W : Submodule ℤ L.Λ) : Prop :=
  Stable M W ∧ IsPrim W ∧ rkL L W = Nat.totient c

/-- Ranks along the canonical chain of a module lattice: multiples of `φ(c)`, and increasing by
at least `φ(c)` at each step. -/
theorem chain_rank (hU : CanonUnique) {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c)
    (C : Chain L) (hC : IsCanonChain L C) :
    ∀ i, i ≤ C.s → Nat.totient c ∣ rkL L (C.X i) ∧ i * Nat.totient c ≤ rkL L (C.X i) := by
  have hdvd : ∀ i, i ≤ C.s → Nat.totient c ∣ rkL L (C.X i) := fun i hi =>
    rank_dvd M hc (chain_stable hU M hc C hC i hi)
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc
  intro i
  induction i with
  | zero =>
    intro _
    refine ⟨hdvd 0 (Nat.zero_le _), by simp⟩
  | succ i ih =>
    intro hi
    have hi' : i < C.s := hi
    obtain ⟨_, hle⟩ := ih hi'.le
    refine ⟨hdvd _ hi, ?_⟩
    obtain ⟨h1, hprim, _⟩ := hC.2.2.1 i hi'
    have hlt : rkL L (C.X i) < rkL L (C.X (i + 1)) := finrank_lt_of_prim hprim h1
    obtain ⟨a, ha⟩ := hdvd i hi'.le
    obtain ⟨b, hb⟩ := hdvd (i + 1) hi
    rw [ha, hb] at hlt
    have : a < b := Nat.lt_of_mul_lt_mul_left hlt
    have : a + 1 ≤ b := this
    calc (i + 1) * Nat.totient c = i * Nat.totient c + Nat.totient c := by ring
      _ ≤ rkL L (C.X i) + Nat.totient c := by omega
      _ = Nat.totient c * (a + 1) := by rw [ha]; ring
      _ ≤ Nat.totient c * b := Nat.mul_le_mul_left _ this
      _ = _ := hb.symm

/-- A saturated rank-one submodule is semistable (Lemma 11.5(b), module version). -/
theorem rank_one_semistable (hU : CanonUnique) {CF : FiltOracle} (hCF : IsCanonFilt CF)
    {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c) {W : Submodule ℤ L.Λ}
    (hW : Line M W) : SemistableQ L ⊥ W := by
  obtain ⟨hst, _, hrk⟩ := hW
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc
  have hr : Module.finrank ℤ W = 1 * Nat.totient c := by rw [one_mul]; exact hrk
  let ME := subMod M hst hr
  obtain ⟨C, hC⟩ : ∃ C : Chain (subEuc L W), IsCanonChain (subEuc L W) C := ⟨_, hCF (subEuc L W)⟩
  have hrank := chain_rank hU ME hc C hC
  have htop : rkL (subEuc L W) (C.X C.s) = Nat.totient c := by
    rw [hC.2.1, rkL_top]; exact hr.trans (one_mul _)
  have hs1 : C.s ≤ 1 := by
    have := (hrank C.s le_rfl).2
    rw [htop] at this
    by_contra hcon
    have : 2 * Nat.totient c ≤ C.s * Nat.totient c := Nat.mul_le_mul_right _ (by omega)
    omega
  have hs0 : C.s ≠ 0 := by
    intro h0
    have h1 : rkL (subEuc L W) (C.X 0) = 0 := by rw [hC.1]; exact rkL_bot _
    have h2 : rkL (subEuc L W) (C.X 0) = rkL (subEuc L W) (C.X C.s) := by rw [h0]
    omega
  have hs : C.s = 1 := by omega
  obtain ⟨_, _, hsem⟩ := hC.2.2.1 0 (by omega)
  have hX1 : C.X 1 = ⊤ := by have := hC.2.1; rwa [hs] at this
  rw [hC.1, hX1] at hsem
  exact (semistable_sub L W).1 hsem

/-- The `ℤ`-span of the vectors `ζ^i z`, that is the submodule `R z`. -/
def Rz {L : EucLat} {c k : ℕ} (M : ModLat L c k) (z : L.Λ) : Submodule ℤ L.Λ :=
  Submodule.span ℤ (Set.range fun i : ℕ => (M.ζ ^ i) z)

theorem mem_Rz_self {L : EucLat} {c k : ℕ} (M : ModLat L c k) (z : L.Λ) : z ∈ Rz M z :=
  Submodule.subset_span ⟨0, by simp⟩

theorem Rz_stable {L : EucLat} {c k : ℕ} (M : ModLat L c k) (z : L.Λ) : Stable M (Rz M z) := by
  intro x hx
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
  · rintro _ ⟨i, rfl⟩
    exact Submodule.subset_span ⟨i + 1, by
      show (M.ζ ^ (i + 1)) z = M.ζ ((M.ζ ^ i) z)
      rw [pow_succ', Module.End.mul_apply]⟩
  · simp
  · intro x y _ _ hx hy; rw [map_add]; exact Submodule.add_mem _ hx hy
  · intro a x _ hx; rw [map_zsmul]; exact Submodule.smul_mem _ _ hx

/-- `R z` is spanned by the first `φ(c)` powers. -/
theorem Rz_eq_span {L : EucLat} {c k : ℕ} (M : ModLat L c k) (z : L.Λ) :
    Rz M z = Submodule.span ℤ (Set.range fun i : Fin (Nat.totient c) => (M.ζ ^ (i : ℕ)) z) := by
  apply le_antisymm
  · refine Submodule.span_le.2 ?_
    rintro _ ⟨n, rfl⟩
    have hmonic : (cyclotomic c ℤ).Monic := cyclotomic.monic c ℤ
    have hdeg : (cyclotomic c ℤ).natDegree = Nat.totient c := natDegree_cyclotomic c ℤ
    have h1 := Polynomial.modByMonic_add_div ((X : ℤ[X]) ^ n) (cyclotomic c ℤ)
    have h2 : aeval M.ζ ((X : ℤ[X]) ^ n %ₘ cyclotomic c ℤ) = M.ζ ^ n := by
      have := congrArg (aeval M.ζ) h1
      simpa [M.root] using this
    have hdlt : ((X : ℤ[X]) ^ n %ₘ cyclotomic c ℤ).natDegree < Nat.totient c ∨
        (X : ℤ[X]) ^ n %ₘ cyclotomic c ℤ = 0 := by
      by_cases h0 : (X : ℤ[X]) ^ n %ₘ cyclotomic c ℤ = 0
      · exact Or.inr h0
      · left
        rw [← hdeg]
        exact natDegree_lt_natDegree h0 (degree_modByMonic_lt _ hmonic)
    show (M.ζ ^ n) z ∈ (Submodule.span ℤ (Set.range fun i : Fin (Nat.totient c) => (M.ζ ^ (i : ℕ)) z) : Set L.Λ)
    rw [← h2]
    rcases hdlt with hd | h0
    · rw [aeval_eq_sum_range' (n := Nat.totient c) (by omega)]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ ?_
      exact Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩
    · rw [h0]; simp
  · refine Submodule.span_mono ?_
    rintro _ ⟨i, rfl⟩
    exact ⟨i, rfl⟩

theorem finrank_Rz_le {L : EucLat} {c k : ℕ} (M : ModLat L c k) (z : L.Λ) :
    Module.finrank ℤ (Rz M z) ≤ Nat.totient c := by
  rw [Rz_eq_span]
  refine (finrank_range_le_card _).trans ?_
  simp

theorem finrank_Rz_eq {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c) {z : L.Λ}
    (hz : z ≠ 0) : Module.finrank ℤ (Rz M z) = Nat.totient c := by
  have hpos : 0 < Module.finrank ℤ (Rz M z) :=
    Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨z, mem_Rz_self M z⟩, by simpa using hz⟩
  obtain ⟨a, ha⟩ := rank_dvd M hc (Rz_stable M z)
  have hle := finrank_Rz_le M z
  have hφ : 0 < Nat.totient c := Nat.totient_pos.2 hc
  rw [ha] at hpos hle ⊢
  have : a = 1 := by
    rcases Nat.lt_or_ge a 2 with h | h
    · have : 0 < a := Nat.pos_of_mul_pos_left hpos
      omega
    · have := Nat.mul_le_mul_left (Nat.totient c) h
      omega
  rw [this, mul_one]

/-- The saturation of `R z` is a saturated rank-one submodule containing `z`
(Lemma 11.5(c), module version). -/
theorem line_sat_Rz {L : EucLat} {c k : ℕ} (M : ModLat L c k) (hc : 0 < c) {z : L.Λ}
    (hz : z ≠ 0) : Line M (sat (Rz M z)) := by
  refine ⟨?_, sat_prim _, ?_⟩
  · rintro x ⟨n, hn, hx⟩
    refine ⟨n, hn, ?_⟩
    rw [← map_nsmul]
    exact Rz_stable M z _ hx
  · show Module.finrank ℤ (sat (Rz M z)) = _
    rw [← finrank_sat]
    exact finrank_Rz_eq M hc hz

theorem mem_sat_Rz {L : EucLat} {c k : ℕ} (M : ModLat L c k) (z : L.Λ) : z ∈ sat (Rz M z) :=
  le_sat _ (mem_Rz_self M z)

/-- `nd(Λ ∩ Kz) ≤ nd(R z)`: the saturation of `R z` is denser than `R z`. -/
theorem nd_sat_Rz_le (h105 : L105Idx) {L : EucLat} {c k : ℕ} (M : ModLat L c k) (z : L.Λ) :
    nd L (sat (Rz M z)) ≤ nd L (Rz M z) :=
  h105 L (Rz M z) (sat (Rz M z)) (le_sat _) (finrank_sat (Rz M z))

end U12Y2
