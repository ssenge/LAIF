import Mathlib
import Targets.LatDefs

/-!
# Unit T12_HN_unique: uniqueness of the canonical filtration

Mathematics.  For a lattice `M` and two chains `W` (length `k`) and `W'` (length `k'`) that satisfy
`Herm.IsCanFilt`, we have `k = k'` and `W i = W' i` for all `i ≤ k`.  Proof by induction on `i`: `W (i+1)` is the
largest `O_F`-stable subgroup above `W i` of maximal quotient slope, and so is `W' (i+1)`; two such subgroups
contain each other.  Proof: README, "Smooth conductors", Lemma 4(b) and Lemma 6(b) (terms of the
canonical filtration, first term).
-/

open Targets NumberField

namespace Targets

/-- One step of uniqueness: if two canonical chains agree at `i`, they agree at `i + 1`. -/
theorem canFilt_step {F : Type} [Field F] [NumberField F] {V : Type} [AddCommGroup V]
    [Module F V] (H : Herm F V) (M : Submodule ℤ V)
    (W W' : ℕ → Submodule ℤ V) (k k' i : ℕ) (h : H.IsCanFilt M W k) (h' : H.IsCanFilt M W' k')
    (hi : i < k) (hi' : i < k') (e : W i = W' i) : W (i + 1) = W' (i + 1) := by
  obtain ⟨-, -, hs⟩ := h
  obtain ⟨-, -, hs'⟩ := h'
  obtain ⟨o, sat, le, rl, mx, lg⟩ := hs i hi
  obtain ⟨o', sat', le', rl', mx', lg'⟩ := hs' i hi'
  rw [← e] at le' rl' mx' lg'
  have h1 := mx' _ o le sat.1 rl
  have h2 := mx _ o' le' sat'.1 rl'
  have h3 : H.relSlope (W i) (W (i + 1)) = H.relSlope (W i) (W' (i + 1)) := le_antisymm h1 h2
  exact le_antisymm (lg' _ o le sat.1 rl h3) (lg _ o' le' sat'.1 rl' h3.symm)

theorem canFilt_unique {F : Type} [Field F] [NumberField F] [IsTotallyReal F] {V : Type} [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (H : Herm F V) (M : Submodule ℤ V)
    (W W' : ℕ → Submodule ℤ V) (k k' : ℕ) (h : H.IsCanFilt M W k) (h' : H.IsCanFilt M W' k') :
    k = k' ∧ ∀ i ≤ k, W i = W' i := by
  have agree : ∀ i, i ≤ k → i ≤ k' → W i = W' i := by
    intro i
    induction i with
    | zero => intro _ _; rw [h.1, h'.1]
    | succ n ih =>
      intro a b
      exact canFilt_step H M W W' k k' n h h' (by omega) (by omega) (ih (by omega) (by omega))
  -- a chain cannot continue past `M`
  have stop : ∀ (A B : ℕ → Submodule ℤ V) (a b : ℕ), H.IsCanFilt M A a → H.IsCanFilt M B b →
      a < b → A a = B a → False := by
    intro A B a b hA hB hab e
    obtain ⟨-, -, hs'⟩ := hB
    obtain ⟨-, sat, le, rl, -⟩ := hs' a hab
    have : B (a + 1) = B a := by
      apply le_antisymm
      · rw [← e, hA.2.1]; exact sat.1
      · exact le
    rw [this] at rl
    exact lt_irrefl _ rl
  have hk : k = k' := by
    rcases lt_trichotomy k k' with c | c | c
    · exact (stop W W' k k' h h' c (agree k le_rfl c.le)).elim
    · exact c
    · exact (stop W' W k' k h' h c (agree k' c.le le_rfl).symm).elim
  exact ⟨hk, fun i hi => agree i hi (hk ▸ hi)⟩

noncomputable section
open Classical

/-- membership in `intLat N`: all coordinates are integers. -/
theorem mem_intLat {N : ℕ} (x : Fin N → ℚ) : x ∈ intLat N ↔ ∀ i, ∃ z : ℤ, x i = z := by
  constructor
  · intro hx
    unfold intLat at hx
    induction hx using Submodule.span_induction with
    | mem y hy => obtain ⟨j, rfl⟩ := hy; intro i; by_cases h : j = i
                  · subst h; exact ⟨1, by simp⟩
                  · exact ⟨0, by simp [Pi.single_apply, Ne.symm h]⟩
    | zero => intro i; exact ⟨0, by simp⟩
    | add a b _ _ ha hb => intro i; obtain ⟨p, hp⟩ := ha i; obtain ⟨q, hq⟩ := hb i; exact ⟨p+q, by simp [hp, hq]⟩
    | smul n a _ ha => intro i; obtain ⟨p, hp⟩ := ha i; exact ⟨n*p, by simp [hp]⟩
  · intro h
    choose z hz using h
    have : x = ∑ i, (z i) • Pi.single i (1:ℚ) := by
      funext j
      simp [Finset.sum_apply, Pi.single_apply, hz j]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

theorem oStable_rat (S : Submodule ℤ (Fin N → ℚ)) : IsOStable ℚ S := by
  intro a x hx
  have : ∃ m : ℤ, (a : ℚ) = m := by
    have := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ) (x := (a:ℚ))).mp a.2
    obtain ⟨m, hm⟩ := this
    exact ⟨m, hm.symm⟩
  obtain ⟨m, hm⟩ := this
  rw [hm]
  have : (m : ℚ) • x = m • x := by rw [Int.cast_smul_eq_zsmul]
  rw [this]; exact S.smul_mem m hx


theorem intLat_fg (N : ℕ) : (intLat N).FG := by
  unfold intLat
  exact ⟨Finset.univ.image fun i : Fin N => Pi.single i (1 : ℚ), by simp⟩

theorem exists_zbasis {N : ℕ} (T : Submodule ℤ (Fin N → ℚ)) (hT : T ≤ intLat N) :
    ∃ (n : ℕ) (b : Fin n → (Fin N → ℚ)), IsZBasisOf T b := by
  have hfg : T.FG := by
    have : Module.Finite ℤ (intLat N) := Module.Finite.iff_fg.mpr (intLat_fg N)
    have h1 : (T.comap (intLat N).subtype).FG := IsNoetherian.noetherian _
    have := h1.map (intLat N).subtype
    rwa [Submodule.map_comap_subtype, inf_eq_right.mpr hT] at this
  have : Module.Finite ℤ T := Module.Finite.iff_fg.mpr hfg
  let bs := Module.finBasis ℤ T
  refine ⟨_, fun i => (bs i : Fin N → ℚ), ?_, ?_⟩
  · have := bs.linearIndependent
    exact this.map' T.subtype (by simp)
  · apply le_antisymm
    · rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; exact (bs i).2
    · intro x hx
      have := bs.mem_span ⟨x, hx⟩
      have h2 := Submodule.apply_mem_span_image_of_mem_span T.subtype this
      have e : (T.subtype '' Set.range bs) = Set.range fun i => (bs i : Fin N → ℚ) := by
        ext y; simp
      rwa [e] at h2

/-- For a `Z`-basis of a sublattice of `Q^N`, the number of vectors is the rank. -/
theorem zbasis_card {N : ℕ} (T : Submodule ℤ (Fin N → ℚ)) {n : ℕ} (b : Fin n → (Fin N → ℚ))
    (hb : IsZBasisOf T b) : n = rk ℚ T := by
  unfold rk
  have h1 : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb.1
  have h2 : Submodule.span ℚ (T : Set (Fin N → ℚ)) = Submodule.span ℚ (Set.range b) := by
    rw [← hb.2]; exact Submodule.span_span_of_tower ℤ ℚ _
  rw [h2, finrank_span_eq_card h1]; simp

abbrev Hd : Herm ℚ (Fin 2 → ℚ) := euclid (N := 2) (Matrix.diagonal ![1, 4])

theorem Hd_h (σ : ℚ →+* ℝ) (x y : Fin 2 → ℚ) :
    Hd.h σ (Hd.ι σ x) (Hd.ι σ y) = (x 0 : ℝ) * y 0 + 4 * (x 1 : ℝ) * y 1 := by
  change Matrix.toLinearMap₂' ℝ (Matrix.diagonal ![1, 4]) (fun i => σ (x i)) (fun i => σ (y i)) = _
  rw [Matrix.toLinearMap₂'_apply']
  simp [dotProduct, Fin.sum_univ_two, Matrix.mulVec, Matrix.diagonal_apply, eq_ratCast σ]
  ring

theorem Hd_gramDet {n : ℕ} (b : Fin n → (Fin 2 → ℚ)) :
    Hd.gramDet b = (Matrix.of fun i j : Fin n => (b i 0 : ℝ) * b j 0 + 4 * (b i 1 : ℝ) * b j 1).det := by
  unfold Herm.gramDet
  congr 1
  ext i j
  simp only [Matrix.of_apply]
  rw [Fintype.sum_subsingleton _ (Rat.castHom ℝ)]
  exact Hd_h _ _ _


theorem deg_spec (T : Submodule ℤ (Fin 2 → ℚ)) (hT : T ≤ intLat 2) :
    ∃ (n : ℕ) (b : Fin n → (Fin 2 → ℚ)), IsZBasisOf T b ∧ n = rk ℚ T ∧
      Hd.deg T = -(1 / 2) * Real.log |Hd.gramDet b| := by
  have hb := exists_zbasis T hT
  refine ⟨_, hb.choose_spec.choose, hb.choose_spec.choose_spec, ?_, ?_⟩
  · exact zbasis_card T _ hb.choose_spec.choose_spec
  · unfold Herm.deg
    rw [dif_pos hb]
    have hn := zbasis_card T _ hb.choose_spec.choose_spec
    simp [Module.finrank_self]

theorem gram0 (b : Fin 0 → (Fin 2 → ℚ)) : Hd.gramDet b = 1 := by
  rw [Hd_gramDet]; simp

theorem gram1 (b : Fin 1 → (Fin 2 → ℚ)) :
    Hd.gramDet b = (b 0 0 : ℝ) * b 0 0 + 4 * (b 0 1 : ℝ) * b 0 1 := by
  rw [Hd_gramDet, Matrix.det_fin_one]; simp

theorem gram2 (b : Fin 2 → (Fin 2 → ℚ)) :
    Hd.gramDet b = 4 * ((b 0 0 * b 1 1 - b 0 1 * b 1 0 : ℚ) : ℝ) ^ 2 := by
  rw [Hd_gramDet, Matrix.det_fin_two]; simp; ring


theorem basis_int {T : Submodule ℤ (Fin 2 → ℚ)} (hT : T ≤ intLat 2) {n : ℕ} {b : Fin n → (Fin 2 → ℚ)}
    (hb : IsZBasisOf T b) (i : Fin n) (j : Fin 2) : ∃ z : ℤ, b i j = z := by
  have : b i ∈ T := by rw [← hb.2]; exact Submodule.subset_span ⟨i, rfl⟩
  exact (mem_intLat _).mp (hT this) j

theorem deg_rk0 (T : Submodule ℤ (Fin 2 → ℚ)) (hT : T ≤ intLat 2) (h0 : rk ℚ T = 0) : Hd.deg T = 0 := by
  obtain ⟨n, b, hb, hn, hd⟩ := deg_spec T hT
  have : n = 0 := by omega
  subst this
  rw [hd, gram0]; simp

/-- the integer determinant of a basis of a rank two sublattice -/
theorem rk2_det (T : Submodule ℤ (Fin 2 → ℚ)) (hT : T ≤ intLat 2) (h2 : rk ℚ T = 2) :
    ∃ (b : Fin 2 → (Fin 2 → ℚ)) (d : ℤ), IsZBasisOf T b ∧ d ≠ 0 ∧
      (b 0 0 * b 1 1 - b 0 1 * b 1 0 : ℚ) = d ∧ Hd.deg T = -(1 / 2) * Real.log |4 * (d : ℝ) ^ 2| := by
  obtain ⟨n, b, hb, hn, hd⟩ := deg_spec T hT
  have : n = 2 := by omega
  subst this
  obtain ⟨x0, hx0⟩ := basis_int hT hb 0 0
  obtain ⟨y0, hy0⟩ := basis_int hT hb 0 1
  obtain ⟨x1, hx1⟩ := basis_int hT hb 1 0
  obtain ⟨y1, hy1⟩ := basis_int hT hb 1 1
  have hd' : (b 0 0 * b 1 1 - b 0 1 * b 1 0 : ℚ) = ((x0 * y1 - y0 * x1 : ℤ) : ℚ) := by
    rw [hx0, hy0, hx1, hy1]; push_cast; ring
  refine ⟨b, x0 * y1 - y0 * x1, hb, ?_, hd', ?_⟩
  · intro h0
    have hli : LinearIndependent ℚ b := (LinearIndependent.iff_fractionRing ℤ ℚ).mp hb.1
    have hb' : b = ![b 0, b 1] := by ext i j; fin_cases i <;> rfl
    rw [hb', LinearIndependent.pair_iff] at hli
    have e := hli (y1 : ℚ) (-(y0 : ℚ))
    have e2 := hli (x1 : ℚ) (-(x0 : ℚ))
    have h0' : (x0 * y1 - y0 * x1 : ℚ) = 0 := by exact_mod_cast h0
    have c1 : (y1 : ℚ) • b 0 + (-(y0 : ℚ)) • b 1 = 0 := by
      ext j; fin_cases j
      · simp [hx0, hx1, hy0, hy1]; linear_combination h0'
      · simp [hx0, hx1, hy0, hy1]; ring
    have c2 : (x1 : ℚ) • b 0 + (-(x0 : ℚ)) • b 1 = 0 := by
      ext j; fin_cases j
      · simp [hx0, hx1, hy0, hy1]; ring
      · simp [hx0, hx1, hy0, hy1]; linear_combination -h0'
    obtain ⟨a1, a2⟩ := e c1
    obtain ⟨a3, a4⟩ := e2 c2
    have z1 : (y0:ℚ) = 0 := by linarith
    have z2 : (x0:ℚ) = 0 := by linarith
    have hv : b 0 = 0 := by
      ext j; fin_cases j
      · simp [hx0, z2]
      · simp [hy0, z1]
    have := hb.1.ne_zero 0
    exact this hv
  · rw [hd, gram2, hd']; push_cast; rfl

theorem log4 : Real.log 4 = 2 * Real.log 2 := by
  rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num

theorem deg_rk2_le (T : Submodule ℤ (Fin 2 → ℚ)) (hT : T ≤ intLat 2) (h2 : rk ℚ T = 2) :
    Hd.deg T ≤ -Real.log 2 := by
  obtain ⟨b, d, -, hd0, -, hd⟩ := rk2_det T hT h2
  rw [hd]
  have h1 : (1:ℝ) ≤ (d:ℝ) ^ 2 := by
    have : (1:ℤ) ≤ d ^ 2 := by nlinarith [sq_pos_of_ne_zero hd0]
    exact_mod_cast this
  have h4 : (4:ℝ) ≤ |4 * (d:ℝ) ^ 2| := by rw [abs_of_nonneg (by positivity)]; linarith
  have := Real.log_le_log (by norm_num) h4
  rw [log4] at this
  linarith

theorem deg_intLat : Hd.deg (intLat 2) = -Real.log 2 := by
  obtain ⟨b, d, hb, hd0, hdq, hd⟩ := rk2_det (intLat 2) le_rfl (by
    unfold rk
    have : Submodule.span ℚ ((intLat 2 : Submodule ℤ (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) = ⊤ := by
      rw [eq_top_iff]; intro x _
      have : x = ∑ i, x i • (Pi.single i (1:ℚ) : Fin 2 → ℚ) := by
        funext j; simp [Finset.sum_apply, Pi.single_apply]
      rw [this]
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ((Submodule.subset_span ⟨i, rfl⟩ : Pi.single i (1:ℚ) ∈ intLat 2)))
    rw [this]; simp)
  rw [hd]
  obtain ⟨x0, hx0⟩ := basis_int le_rfl hb 0 0
  obtain ⟨y0, hy0⟩ := basis_int le_rfl hb 0 1
  obtain ⟨x1, hx1⟩ := basis_int le_rfl hb 1 0
  obtain ⟨y1, hy1⟩ := basis_int le_rfl hb 1 1
  have he : ∀ v : Fin 2 → ℚ, v ∈ intLat 2 → ∃ c : Fin 2 → ℤ, c 0 • b 0 + c 1 • b 1 = v := by
    intro v hv
    rw [← hb.2, Submodule.mem_span_range_iff_exists_fun] at hv
    obtain ⟨c, hc⟩ := hv
    exact ⟨c, by simpa [Fin.sum_univ_two] using hc⟩
  obtain ⟨c, hc⟩ := he (Pi.single 0 1) (Submodule.subset_span ⟨0, rfl⟩)
  obtain ⟨c', hc'⟩ := he (Pi.single 1 1) (Submodule.subset_span ⟨1, rfl⟩)
  have q1 := congrFun hc 0
  have q2 := congrFun hc 1
  have q3 := congrFun hc' 0
  have q4 := congrFun hc' 1
  simp [hx0, hy0, hx1, hy1] at q1 q2 q3 q4
  have e1 : (c 0 * x0 + c 1 * x1 : ℤ) = 1 := by exact_mod_cast q1
  have e2 : (c 0 * y0 + c 1 * y1 : ℤ) = 0 := by exact_mod_cast q2
  have e3 : (c' 0 * x0 + c' 1 * x1 : ℤ) = 0 := by exact_mod_cast q3
  have e4 : (c' 0 * y0 + c' 1 * y1 : ℤ) = 1 := by exact_mod_cast q4
  have hdet : (c 0 * c' 1 - c 1 * c' 0) * (x0 * y1 - y0 * x1) = 1 := by
    have : (c 0 * c' 1 - c 1 * c' 0) * (x0 * y1 - y0 * x1) =
        (c 0 * x0 + c 1 * x1) * (c' 0 * y0 + c' 1 * y1) -
        (c 0 * y0 + c 1 * y1) * (c' 0 * x0 + c' 1 * x1) := by ring
    rw [this, e1, e2, e3, e4]; norm_num
  have hdd : d = x0 * y1 - y0 * x1 := by
    rw [hx0, hy0, hx1, hy1] at hdq
    exact_mod_cast hdq.symm
  rw [← hdd] at hdet
  have hu : d = 1 ∨ d = -1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hdet))
  have hsq : (d:ℝ) ^ 2 = 1 := by rcases hu with h | h <;> simp [h]
  rw [hsq]
  have : |4 * (1:ℝ)| = 2 ^ 2 := by norm_num
  rw [this, Real.log_pow]; push_cast; ring

abbrev E1 : Submodule ℤ (Fin 2 → ℚ) := Submodule.span ℤ {(![1, 0] : Fin 2 → ℚ)}

theorem E1_le : E1 ≤ intLat 2 := by
  rw [Submodule.span_le]
  intro x hx
  rw [Set.mem_singleton_iff.mp hx, SetLike.mem_coe, mem_intLat]
  intro i; fin_cases i
  · exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

theorem rk_bot : rk ℚ (⊥ : Submodule ℤ (Fin 2 → ℚ)) = 0 := by
  unfold rk; simp

theorem rk_E1 : rk ℚ E1 = 1 := by
  unfold rk
  rw [Submodule.span_span_of_tower ℤ ℚ]
  rw [finrank_span_singleton]
  intro h
  have := congrFun h 0
  simp at this

theorem rk_intLat : rk ℚ (intLat 2) = 2 := by
  unfold rk
  have : Submodule.span ℚ ((intLat 2 : Submodule ℤ (Fin 2 → ℚ)) : Set (Fin 2 → ℚ)) = ⊤ := by
    rw [eq_top_iff]; intro x _
    have : x = ∑ i, x i • (Pi.single i (1:ℚ) : Fin 2 → ℚ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [this]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
      (Submodule.subset_span ((Submodule.subset_span ⟨i, rfl⟩ : Pi.single i (1:ℚ) ∈ intLat 2)))
  rw [this]; simp

theorem rk_le_two (T : Submodule ℤ (Fin 2 → ℚ)) : rk ℚ T ≤ 2 := by
  unfold rk
  have := Submodule.finrank_le (Submodule.span ℚ (T : Set (Fin 2 → ℚ)))
  simpa using this

theorem rk1_struct (T : Submodule ℤ (Fin 2 → ℚ)) (hT : T ≤ intLat 2) (h1 : rk ℚ T = 1) :
    ∃ x y : ℤ, (x ≠ 0 ∨ y ≠ 0) ∧ T = Submodule.span ℤ {(![x, y] : Fin 2 → ℚ)} ∧
      Hd.deg T = -(1 / 2) * Real.log |(x : ℝ) * x + 4 * y * y| := by
  obtain ⟨n, b, hb, hn, hd⟩ := deg_spec T hT
  have : n = 1 := by omega
  subst this
  obtain ⟨x, hx⟩ := basis_int hT hb 0 0
  obtain ⟨y, hy⟩ := basis_int hT hb 0 1
  have hbv : b 0 = ![(x:ℚ), y] := by ext j; fin_cases j <;> simp [hx, hy]
  refine ⟨x, y, ?_, ?_, ?_⟩
  · by_contra hcon
    push_neg at hcon
    have : b 0 = 0 := by rw [hbv, hcon.1, hcon.2]; ext j; fin_cases j <;> simp
    exact hb.1.ne_zero 0 this
  · rw [← hbv, ← hb.2]; congr 1; simp [Set.range_unique]
  · rw [hd, gram1, hx, hy]; push_cast; rfl

theorem gram_ge_one (x y : ℤ) (h : x ≠ 0 ∨ y ≠ 0) : (1:ℝ) ≤ (x:ℝ) * x + 4 * y * y := by
  have : (1:ℤ) ≤ x * x + 4 * y * y := by
    rcases h with h | h
    · nlinarith [mul_self_pos.mpr h, mul_self_nonneg y]
    · nlinarith [mul_self_pos.mpr h, mul_self_nonneg x]
  exact_mod_cast this

theorem deg_rk1_le (T : Submodule ℤ (Fin 2 → ℚ)) (hT : T ≤ intLat 2) (h1 : rk ℚ T = 1) :
    Hd.deg T ≤ 0 ∧ (Hd.deg T = 0 → T ≤ E1) := by
  obtain ⟨x, y, hxy, hTe, hd⟩ := rk1_struct T hT h1
  have hg := gram_ge_one x y hxy
  rw [abs_of_pos (by linarith)] at hd
  have hl : 0 ≤ Real.log ((x:ℝ) * x + 4 * y * y) := Real.log_nonneg hg
  refine ⟨by rw [hd]; linarith, fun h0 => ?_⟩
  rw [hd] at h0
  have hl0 : Real.log ((x:ℝ) * x + 4 * y * y) = 0 := by linarith
  have hg1 : (x:ℝ) * x + 4 * y * y = 1 := by
    rcases Real.log_eq_zero.mp hl0 with h | h | h <;> linarith
  have hz : x * x + 4 * y * y = 1 := by exact_mod_cast hg1
  have hy : y = 0 := by
    by_contra hy0
    have := mul_self_pos.mpr hy0
    nlinarith [mul_self_nonneg x]
  subst hy
  rw [hTe, Submodule.span_le]
  intro v hv
  rw [Set.mem_singleton_iff.mp hv]
  have : (![(x:ℚ), ((0:ℤ):ℚ)] : Fin 2 → ℚ) = x • (![1, 0] : Fin 2 → ℚ) := by
    ext j; fin_cases j <;> simp
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)

theorem deg_E1 : Hd.deg E1 = 0 := by
  obtain ⟨x, y, hxy, hTe, hd⟩ := rk1_struct E1 E1_le rk_E1
  have hg := gram_ge_one x y hxy
  rw [abs_of_pos (by linarith)] at hd
  -- e1 lies in the span of the generator
  have h1 : (![1, 0] : Fin 2 → ℚ) ∈ Submodule.span ℤ {(![(x:ℚ), y] : Fin 2 → ℚ)} := by
    rw [← hTe]; exact Submodule.subset_span rfl
  have h2 : (![(x:ℚ), y] : Fin 2 → ℚ) ∈ E1 := by rw [hTe]; exact Submodule.subset_span rfl
  rw [Submodule.mem_span_singleton] at h1 h2
  obtain ⟨c, hc⟩ := h1
  obtain ⟨m, hm⟩ := h2
  have a1 := congrFun hc 0
  have a2 := congrFun hm 1
  have a3 := congrFun hm 0
  simp at a1 a2 a3
  have hy : y = 0 := by exact_mod_cast a2.symm
  have hcx : c * x = 1 := by exact_mod_cast a1
  have hxx : x * x = 1 := by
    have : x * x = (c * x) * (x * x) := by rw [hcx]; ring
    have hx1 : x = 1 ∨ x = -1 := Int.isUnit_iff.mp (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact hcx))
    rcases hx1 with h | h <;> simp [h]
  rw [hd, hy]
  have : (x:ℝ) * x = 1 := by exact_mod_cast hxx
  simp [this]

theorem relSlope_bot (T : Submodule ℤ (Fin 2 → ℚ)) (hT : T ≤ intLat 2) :
    Hd.relSlope ⊥ T = Hd.deg T / (rk ℚ T : ℝ) := by
  have : Hd.deg ⊥ = 0 := deg_rk0 _ bot_le rk_bot
  simp [Herm.relSlope, this, rk_bot]

theorem sat_E1 : IsSaturatedIn ℚ (intLat 2) E1 := by
  refine ⟨E1_le, fun x hx hs => ?_⟩
  rw [Submodule.span_span_of_tower ℤ ℚ] at hs
  rw [Submodule.mem_span_singleton] at hs
  obtain ⟨q, hq⟩ := hs
  obtain ⟨z, hz⟩ := (mem_intLat x).mp hx 0
  have h0 := congrFun hq 0
  simp at h0
  rw [Submodule.mem_span_singleton]
  refine ⟨z, ?_⟩
  rw [← hq]
  ext j; fin_cases j
  · simp [h0, hz]
  · simp

theorem sat_self (M : Submodule ℤ (Fin 2 → ℚ)) : IsSaturatedIn ℚ M M := ⟨le_rfl, fun x hx _ => hx⟩

theorem sat_bot : IsSaturatedIn ℚ (intLat 2) ⊥ := by
  refine ⟨bot_le, fun x _ hs => ?_⟩
  simpa using hs

def Wc : ℕ → Submodule ℤ (Fin 2 → ℚ) := fun i => if i = 0 then ⊥ else if i = 1 then E1 else intLat 2

theorem Wc0 : Wc 0 = ⊥ := by simp [Wc]
theorem Wc1 : Wc 1 = E1 := by simp [Wc]
theorem Wc2 : Wc 2 = intLat 2 := by simp [Wc]

/-- Non-vacuity: for the lattice `Z^2` with Gram matrix `diag(1, 4)` the chain `(⊥, Z^2)` of length one is not
canonical, because the sublattice `Z e_1` has slope `0`, larger than the slope `-(1/2) ln 2` of `Z^2`; the chain
`(⊥, Z e_1, Z^2)` of length two is canonical. -/
theorem canFilt_content :
    ¬ (euclid (N := 2) (Matrix.diagonal ![1, 4])).IsCanFilt (intLat 2)
        (fun i => if i = 0 then ⊥ else intLat 2) 1 ∧
      (euclid (N := 2) (Matrix.diagonal ![1, 4])).IsCanFilt (intLat 2)
        (fun i => if i = 0 then ⊥ else if i = 1 then Submodule.span ℤ {(![1, 0] : Fin 2 → ℚ)} else intLat 2) 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrk1 : rk ℚ E1 = 1 := rk_E1
  constructor
  · intro h
    obtain ⟨-, -, hs⟩ := h
    obtain ⟨-, -, -, -, mx, -⟩ := hs 0 (by norm_num)
    have := mx E1 (oStable_rat _) (by simp) E1_le (by simp [rk_bot, rk_E1])
    simp only [if_true, show (0:ℕ) + 1 ≠ 0 from by omega, if_false] at this
    rw [relSlope_bot _ E1_le, relSlope_bot _ le_rfl, deg_E1, deg_intLat, rk_E1, rk_intLat] at this
    norm_num at this
    linarith
  · show Hd.IsCanFilt (intLat 2) Wc 2
    refine ⟨Wc0, Wc2, fun i hi => ?_⟩
    interval_cases i
    · rw [Wc0, show (0:ℕ) + 1 = 1 from rfl, Wc1]
      refine ⟨oStable_rat _, sat_E1, bot_le, by simp [rk_bot, rk_E1], ?_, ?_⟩
      · intro T _ _ hTM hr
        rw [rk_bot] at hr
        rw [relSlope_bot _ hTM, relSlope_bot _ E1_le, deg_E1]
        have h2 := rk_le_two T
        have hc : rk ℚ T = 1 ∨ rk ℚ T = 2 := by omega
        rw [rk_E1]
        rcases hc with hc | hc
        · have := (deg_rk1_le T hTM hc).1
          rw [hc]; simp; linarith
        · have := deg_rk2_le T hTM hc
          rw [hc]; simp
          have : Hd.deg T / 2 ≤ 0 := by linarith
          simpa using this
      · intro T _ _ hTM hr heq
        rw [rk_bot] at hr
        rw [relSlope_bot _ hTM, relSlope_bot _ E1_le, deg_E1, rk_E1] at heq
        have h2 := rk_le_two T
        have hc : rk ℚ T = 1 ∨ rk ℚ T = 2 := by omega
        rcases hc with hc | hc
        · rw [hc] at heq
          simp at heq
          exact (deg_rk1_le T hTM hc).2 heq
        · have := deg_rk2_le T hTM hc
          rw [hc] at heq
          simp at heq
          linarith
    · rw [show (1:ℕ) + 1 = 2 from rfl, Wc1, Wc2]
      refine ⟨oStable_rat _, sat_self _, E1_le, by simp [rk_E1, rk_intLat], ?_, ?_⟩
      · intro T _ hET hTM hr
        rw [rk_E1] at hr
        have h2 := rk_le_two T
        have hc : rk ℚ T = 2 := by omega
        have := deg_rk2_le T hTM hc
        simp only [Herm.relSlope]
        rw [deg_E1, deg_intLat, rk_E1, rk_intLat, hc]
        norm_num
        linarith
      · intro T _ _ hTM _ _
        exact hTM

end

end Targets
