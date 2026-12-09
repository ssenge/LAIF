import Mathlib

/-!
# From parametric shortest paths to time-dependent shortest paths

A path is a list of edges `(c, d)`; its parametric cost at the parameter `s` is `cost es s = Σ c + s Σ d`.
The time-dependent edge with the same data has the arrival function `t ↦ t + max 0 (c + ε d t)`, which is
FIFO for `ε |d| ≤ 1` (`edge_fifo`) and never arrives before departure; `arr ε es t` composes these along the path.

* `arr_close`: if every edge weight is nonnegative at the times of the window `[t, t + S]` and the path arrives by
  `t + S`, then `arr ε es t - t` differs from `cost es (ε t)` by at most `ε D S |es|`.
* `arr_le`: a bound `W` on the edge travel times gives arrival by `t + |es| W`.
* `Witness F a b M`: points `x₀ < … < x_M` in `[a, b]` at which consecutive sets of minimizers of the family `F` are
  disjoint. For a finite family of lines this is the same as `M` breakpoints of the lower envelope in `[a, b]`.
* `witness_transfer`: if the parametric family of finitely many paths with weights in `[0, W]` on `[a, b + η]` has a
  witness of size `M` on `[a, b]`, then for all small `ε > 0` the time-dependent family has a witness of size `M` on
  `[a / ε, b / ε]`. Hence the time-dependent arrival function has at least as many breakpoints.
* `witness_transfer_nonvacuous`: two parallel edges `1 + s` and `2 - s` satisfy all hypotheses with `M = 1`, and
  `not_witness_single` shows that a single path never has a witness of size `1`.
-/

namespace ParamTransfer

noncomputable def arr (ε : ℝ) : List (ℝ × ℝ) → ℝ → ℝ
  | [], t => t
  | x :: es, t => arr ε es (t + max 0 (x.1 + ε * x.2 * t))

def cost (es : List (ℝ × ℝ)) (s : ℝ) : ℝ := (es.map Prod.fst).sum + s * (es.map Prod.snd).sum

theorem edge_fifo (ε c d : ℝ) (h : 0 ≤ 1 + ε * d) :
    Monotone (fun t : ℝ => t + max 0 (c + ε * d * t)) ∧ ∀ t : ℝ, t ≤ t + max 0 (c + ε * d * t) := by
  refine ⟨fun t t' htt => ?_, fun t => le_add_of_nonneg_right (le_max_left _ _)⟩
  have e : ∀ u : ℝ, u + max 0 (c + ε * d * u) = max u (c + (1 + ε * d) * u) := fun u => by
    rw [← max_add_add_left]; congr 1 <;> ring
  simp only [e]
  exact max_le_max htt (by nlinarith [mul_le_mul_of_nonneg_left htt h])

theorem arr_ge (ε : ℝ) : ∀ (es : List (ℝ × ℝ)) (t : ℝ), t ≤ arr ε es t
  | [], t => le_refl t
  | x :: es, t => le_trans (le_add_of_nonneg_right (le_max_left _ _)) (arr_ge ε es _)

theorem abs_sum_snd_le (D : ℝ) : ∀ (es : List (ℝ × ℝ)), (∀ x ∈ es, |x.2| ≤ D) →
    |(es.map Prod.snd).sum| ≤ es.length * D
  | [], _ => by simp
  | x :: es, h => by
    have h1 := h x (by simp)
    have h2 := abs_sum_snd_le D es (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_succ]
    calc |x.2 + (es.map Prod.snd).sum| ≤ |x.2| + |(es.map Prod.snd).sum| := abs_add_le _ _
      _ ≤ D + es.length * D := add_le_add h1 h2
      _ = (es.length + 1) * D := by ring

theorem arr_close (ε D : ℝ) (hε : 0 ≤ ε) : ∀ (es : List (ℝ × ℝ)) (t S : ℝ),
    (∀ x ∈ es, |x.2| ≤ D) →
    (∀ x ∈ es, ∀ τ, t ≤ τ → τ ≤ t + S → 0 ≤ x.1 + ε * x.2 * τ) →
    arr ε es t ≤ t + S →
    |arr ε es t - t - cost es (ε * t)| ≤ ε * D * S * es.length
  | [], t, S, _, _, _ => by simp [arr, cost]
  | x :: es, t, S, hD, hpos, hS => by
    have hS0 : 0 ≤ S := by have := arr_ge ε (x :: es) t; linarith
    have hδ : 0 ≤ x.1 + ε * x.2 * t := hpos x (by simp) t le_rfl (by linarith)
    have harr : arr ε (x :: es) t = arr ε es (t + (x.1 + ε * x.2 * t)) := by
      show arr ε es (t + max 0 (x.1 + ε * x.2 * t)) = _
      rw [max_eq_right hδ]
    rw [harr] at hS ⊢
    have hδS : x.1 + ε * x.2 * t ≤ S := by have := arr_ge ε es (t + (x.1 + ε * x.2 * t)); linarith
    have ih := arr_close ε D hε es (t + (x.1 + ε * x.2 * t)) (S - (x.1 + ε * x.2 * t))
      (fun y hy => hD y (List.mem_cons_of_mem _ hy))
      (fun y hy τ h1 h2 => hpos y (List.mem_cons_of_mem _ hy) τ (by linarith) (by linarith)) (by linarith)
    have hsum := abs_sum_snd_le D es (fun y hy => hD y (List.mem_cons_of_mem _ hy))
    have hD0 : 0 ≤ D := le_trans (abs_nonneg _) (hD x (by simp))
    have key : arr ε es (t + (x.1 + ε * x.2 * t)) - t - cost (x :: es) (ε * t) =
        (arr ε es (t + (x.1 + ε * x.2 * t)) - (t + (x.1 + ε * x.2 * t)) -
          cost es (ε * (t + (x.1 + ε * x.2 * t)))) +
        ε * (x.1 + ε * x.2 * t) * (es.map Prod.snd).sum := by
      simp only [cost, List.map_cons, List.sum_cons]; ring
    rw [key]
    have hm : 0 ≤ ε * (x.1 + ε * x.2 * t) := mul_nonneg hε hδ
    have h2 : |ε * (x.1 + ε * x.2 * t) * (es.map Prod.snd).sum| ≤
        ε * (x.1 + ε * x.2 * t) * (es.length * D) := by
      rw [abs_mul, abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_left hsum hm
    have h3 : 0 ≤ ε * D * S := mul_nonneg (mul_nonneg hε hD0) hS0
    simp only [List.length_cons, Nat.cast_succ]
    calc _ ≤ _ := abs_add_le _ _
      _ ≤ ε * D * (S - (x.1 + ε * x.2 * t)) * es.length + ε * (x.1 + ε * x.2 * t) * (es.length * D) :=
          add_le_add ih h2
      _ = ε * D * S * es.length := by ring
      _ ≤ ε * D * S * (es.length + 1) := by nlinarith

theorem arr_le (ε W : ℝ) (hW : 0 ≤ W) : ∀ (es : List (ℝ × ℝ)) (t : ℝ),
    (∀ x ∈ es, ∀ τ, t ≤ τ → τ ≤ t + es.length * W → max 0 (x.1 + ε * x.2 * τ) ≤ W) →
    arr ε es t ≤ t + es.length * W
  | [], t, _ => by simp [arr]
  | x :: es, t, h => by
    have hn : (0 : ℝ) ≤ es.length := Nat.cast_nonneg _
    have h1 := h x (by simp) t le_rfl (by simp only [List.length_cons, Nat.cast_succ]; nlinarith)
    have hm0 : 0 ≤ max 0 (x.1 + ε * x.2 * t) := le_max_left _ _
    have ih := arr_le ε W hW es (t + max 0 (x.1 + ε * x.2 * t)) (fun y hy τ h2 h3 =>
      h y (List.mem_cons_of_mem _ hy) τ (by linarith)
        (by simp only [List.length_cons, Nat.cast_succ]; linarith))
    show arr ε es (t + max 0 (x.1 + ε * x.2 * t)) ≤ _
    simp only [List.length_cons, Nat.cast_succ]; linarith

/-- The minimizers of the family `F` at the parameter `s`. -/
def argminSet {ι : Type*} (F : ι → ℝ → ℝ) (s : ℝ) : Set ι := {q | ∀ r, F q s ≤ F r s}

/-- Points `x₀ < … < x_M` in `[a, b]` with disjoint consecutive sets of minimizers. -/
def Witness {ι : Type*} (F : ι → ℝ → ℝ) (a b : ℝ) (M : ℕ) : Prop :=
  ∃ x : Fin (M + 1) → ℝ, StrictMono x ∧ (∀ i, a ≤ x i ∧ x i ≤ b) ∧
    ∀ i : Fin M, Disjoint (argminSet F (x i.castSucc)) (argminSet F (x i.succ))

theorem argmin_subset {ι : Type*} [Finite ι] [Nonempty ι] (f g : ι → ℝ) (e δ : ℝ)
    (hclose : ∀ q, |g q - f q| ≤ e)
    (hgap : ∀ q r, (∀ r', f r ≤ f r') → ¬ (∀ r', f q ≤ f r') → f r + δ ≤ f q) (he : 2 * e < δ) :
    {q | ∀ r, g q ≤ g r} ⊆ {q | ∀ r, f q ≤ f r} := by
  intro q hq
  by_contra hn
  obtain ⟨r0, hr0⟩ := Finite.exists_min f
  have h1 := hgap q r0 hr0 hn
  have h2 := hq r0
  have h3 := abs_le.mp (hclose q)
  have h4 := abs_le.mp (hclose r0)
  linarith [h3.1, h4.2]

theorem exists_gap {ι : Type*} [Fintype ι] [Nonempty ι] {M : ℕ} (f : ι → ℝ → ℝ) (x : Fin (M + 1) → ℝ) :
    ∃ δ > 0, ∀ i q r, (∀ r', f r (x i) ≤ f r' (x i)) → ¬ (∀ r', f q (x i) ≤ f r' (x i)) →
      f r (x i) + δ ≤ f q (x i) := by
  let G : Fin (M + 1) × ι × ι → ℝ := fun p =>
    if 0 < f p.2.1 (x p.1) - f p.2.2 (x p.1) then f p.2.1 (x p.1) - f p.2.2 (x p.1) else 1
  refine ⟨Finset.univ.inf' Finset.univ_nonempty G, ?_, ?_⟩
  · show 0 < _
    rw [Finset.lt_inf'_iff]
    intro p _
    simp only [G]; split_ifs with h
    · exact h
    · exact one_pos
  · intro i q r hr hq
    obtain ⟨r', hr'⟩ := not_forall.mp hq
    have hr' := lt_of_not_ge hr'
    have hpos : 0 < f q (x i) - f r (x i) := by linarith [hr r']
    have hle := Finset.inf'_le G (Finset.mem_univ (i, q, r))
    simp only [G, if_pos hpos] at hle
    linarith

theorem witness_transfer {ι : Type*} [Fintype ι] [Nonempty ι] (es : ι → List (ℝ × ℝ))
    (a b η W D : ℝ) (L M : ℕ) (hη : 0 < η) (hW0 : 0 ≤ W) (hD0 : 0 ≤ D)
    (hL : ∀ q, (es q).length ≤ L) (hD : ∀ q, ∀ x ∈ es q, |x.2| ≤ D)
    (hW : ∀ q, ∀ x ∈ es q, ∀ s, a ≤ s → s ≤ b + η → 0 ≤ x.1 + x.2 * s ∧ x.1 + x.2 * s ≤ W)
    (hwit : Witness (fun q s => cost (es q) s) a b M) :
    ∃ ε₀ > 0, ∀ ε, 0 < ε → ε ≤ ε₀ →
      Witness (fun q t => arr ε (es q) t - t) (a * ε⁻¹) (b * ε⁻¹) M := by
  obtain ⟨x, hxm, hxab, hxd⟩ := hwit
  obtain ⟨δ, hδ, hgap⟩ := exists_gap (fun q s => cost (es q) s) x
  have hLW : (0 : ℝ) ≤ L * W := mul_nonneg (Nat.cast_nonneg _) hW0
  have hK : (0 : ℝ) ≤ D * (L * W) * L := mul_nonneg (mul_nonneg hD0 hLW) (Nat.cast_nonneg _)
  refine ⟨min (η / (L * W + 1)) (δ / (4 * (D * (L * W) * L + 1))),
    lt_min (div_pos hη (by linarith)) (div_pos hδ (by linarith)), ?_⟩
  intro ε hε hε0
  have hε1 : ε * (L * W) ≤ η := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < L * W + 1)).mp (le_trans hε0 (min_le_left _ _))
    nlinarith
  have hε2 : 2 * (ε * D * (L * W) * L) < δ := by
    have := (le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (D * (L * W) * L + 1))).mp
      (le_trans hε0 (min_le_right _ _))
    nlinarith
  have hinv : 0 < ε⁻¹ := inv_pos.mpr hε
  have hεy : ∀ i, ε * (x i * ε⁻¹) = x i := fun i => by field_simp
  refine ⟨fun i => x i * ε⁻¹, fun i j h => mul_lt_mul_of_pos_right (hxm h) hinv,
    fun i => ⟨mul_le_mul_of_nonneg_right (hxab i).1 hinv.le,
      mul_le_mul_of_nonneg_right (hxab i).2 hinv.le⟩, ?_⟩
  -- at every witness point the time-dependent minimizers are parametric minimizers
  have hsub : ∀ i : Fin (M + 1), argminSet (fun q t => arr ε (es q) t - t) (x i * ε⁻¹) ⊆
      argminSet (fun q s => cost (es q) s) (x i) := by
    intro i
    have hwin : ∀ q, ∀ y ∈ es q, ∀ τ, x i * ε⁻¹ ≤ τ → τ ≤ x i * ε⁻¹ + L * W →
        0 ≤ y.1 + ε * y.2 * τ ∧ y.1 + ε * y.2 * τ ≤ W := by
      intro q y hy τ h1 h2
      have e1 : ε * y.2 * τ = y.2 * (ε * τ) := by ring
      have l1 : x i ≤ ε * τ := by
        have := mul_le_mul_of_nonneg_left h1 hε.le; rw [hεy] at this; exact this
      have l2 : ε * τ ≤ b + η := by
        have := mul_le_mul_of_nonneg_left h2 hε.le
        rw [mul_add, hεy] at this; linarith [(hxab i).2]
      rw [e1]; exact hW q y hy (ε * τ) (le_trans (hxab i).1 l1) l2
    apply argmin_subset _ _ (ε * D * (L * W) * L) δ
    · intro q
      have hlen : ((es q).length : ℝ) ≤ L := by exact_mod_cast hL q
      have hS : arr ε (es q) (x i * ε⁻¹) ≤ x i * ε⁻¹ + L * W := by
        have := arr_le ε W hW0 (es q) (x i * ε⁻¹) (fun y hy τ h1 h2 =>
          max_le hW0 (hwin q y hy τ h1 (le_trans h2 (by nlinarith))).2)
        nlinarith
      have hc := arr_close ε D hε.le (es q) (x i * ε⁻¹) (L * W) (hD q)
        (fun y hy τ h1 h2 => (hwin q y hy τ h1 h2).1) hS
      rw [hεy] at hc
      have : ε * D * (L * W) * (es q).length ≤ ε * D * (L * W) * L :=
        mul_le_mul_of_nonneg_left hlen (mul_nonneg (mul_nonneg hε.le hD0) hLW)
      simpa using le_trans hc this
    · exact fun q r hr hq => hgap i q r hr hq
    · exact hε2
  intro i
  exact Disjoint.mono (hsub i.castSucc) (hsub i.succ) (hxd i)

/-- Two parallel edges with weights `1 + s` and `2 - s`: all hypotheses of `witness_transfer` hold on `[0, 1]`
with `η = 1/2`, `W = 3`, `D = 1`, `L = 1`, and the parametric family has a witness of size `1`. -/
theorem witness_transfer_nonvacuous :
    let es : Fin 2 → List (ℝ × ℝ) := ![[(1, 1)], [(2, -1)]]
    (∀ q, (es q).length ≤ 1) ∧ (∀ q, ∀ x ∈ es q, |x.2| ≤ 1) ∧
      (∀ q, ∀ x ∈ es q, ∀ s, (0 : ℝ) ≤ s → s ≤ 1 + 1 / 2 → 0 ≤ x.1 + x.2 * s ∧ x.1 + x.2 * s ≤ 3) ∧
      Witness (fun q s => cost (es q) s) 0 1 1 := by
  intro es
  refine ⟨fun q => by fin_cases q <;> simp [es], fun q x hx => ?_, fun q x hx s h1 h2 => ?_, ?_⟩
  · fin_cases q <;> simp [es] at hx <;> subst hx <;> norm_num
  · fin_cases q <;> simp [es] at hx <;> subst hx <;> constructor <;> linarith
  · refine ⟨![0, 1], ?_, ?_, ?_⟩
    · intro i j h; fin_cases i <;> fin_cases j <;> simp_all
    · intro i; fin_cases i <;> norm_num
    · intro i; fin_cases i
      rw [Set.disjoint_left]
      intro q h1 h2
      fin_cases q
      · have := h2 1; norm_num [es, cost] at this
      · have := h1 0; norm_num [es, cost] at this

/-- A single path has the same minimizer everywhere, so it never has a witness of size `1`. -/
theorem not_witness_single (F : Unit → ℝ → ℝ) (a b : ℝ) : ¬ Witness F a b 1 := by
  rintro ⟨x, -, -, hd⟩
  exact Set.disjoint_left.mp (hd 0) (fun r => by cases r; exact le_rfl) (fun r => by cases r; exact le_rfl)

end ParamTransfer
