import Mathlib
import Row.Cut
import Row.ParamsSS

/-!
# The instance family as a `Gadget`

For the parameters of the paper the concrete instance `G(M)` of `Row.Graph` satisfies all fields of `Gadget`
(Lemmas 1 and 2 and the construction), so `theorem1` needs no structural hypothesis.
-/

namespace Row
open V

theorem card_tree {h : ℕ} : Fintype.card (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ))) = 2 ^ (h + 1) - 1 := by
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun d => 2 ^ d) (h + 1), sum_two_pow]

theorem gadget_exists (n S L h p N D : ℕ) (hL : 2 ≤ L) (hW : 4 * 2 ^ L ≤ n) (h1 : 1 ≤ h) (hhL : h ≤ L + 2)
    (hc : 18 * (S + 1) * (2 ^ h) ^ 2 ≤ n) (hp : p = n / (4 * 2 ^ h))
    (hN1 : 4 * (S + 1) * 2 ^ h ≤ L * N) (hN2 : N ≤ 4 * (S + 1) * 2 ^ h) (hD : 2 * h + 9 ≤ D) :
    Nonempty (Gadget n N p L (2 ^ h - 1) h (p * 2 ^ h + 2 * 2 ^ h) D (Adm1 n) IsDist) := by
  classical
  obtain ⟨hcount, -, -, hweight⟩ := param_choice_ss n S L h (2 ^ h) p N 0 hL hW rfl h1 hhL hc hp hN1 hN2
  have hY : 2 ≤ 2 ^ h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ h := Nat.pow_le_pow_right (by norm_num) h1
  have hp1 : 0 < p := by
    rw [hp]
    apply Nat.div_pos _ (by omega)
    have : 4 * 2 ^ h ≤ 18 * (S + 1) * (2 ^ h) ^ 2 := by nlinarith
    omega
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · subst h0; simp at hN1
    · exact h0
  obtain ⟨m, hm⟩ : ∃ m, m = n - (N + p + p * 2 ^ h + 2 * 2 ^ h) := ⟨_, rfl⟩
  have hcard : Fintype.card (V N p h m) = n := by
    rw [card_V, pow_succ]; omega
  let e : V N p h m ≃ Fin n := Fintype.equivFinOfCardEq hcard
  have hH : Hw L h ≤ n := by unfold Hw; omega
  have h2 : 2 * 2 ^ L ≤ n := by omega
  let M0 : Mat N p L := fun _ _ => ⟨0, by positivity⟩
  let B : ℕ → Finset (Fin n) := fun t => Finset.univ.filter (fun u => inB t (e.symm u))
  have hB : ∀ t u, u ∈ B t ↔ inB t (e.symm u) := fun t u => by simp [B]
  refine ⟨{
    net0 := fun M => mkNet e L M none
    net := fun M i => mkNet e L M (some i)
    s := e .s
    B := B
    wP := fun v u => wV L M0 none (e.symm v) (e.symm u)
    bnd := fun t r => (bndV t r).map e
    x := fun j => e (.c j ⟨2 ^ h - 1, by omega⟩)
    dec := fun j d => ⟨(d - (2 ^ L + 2 ^ h + 1)) % 2 ^ L, Nat.mod_lt _ (by positivity)⟩
    adm0 := fun M => adm e M hp1 hN none hH h2
    adm := fun M i => adm e M hp1 hN (some i) hH h2
    hop := fun M i => hopLe e M hp1 hN _ D hD
    decOne := ?_
    src1 := fun M i => rfl
    s_not := ?_
    mono := ?_
    card_le := ?_
    inp1 := ?_
    nbr := ?_
    x_mem := ?_
    reveal := ?_ }⟩
  · -- decOne
    intro M i
    refine ⟨e .s, e (.v i), Hw L h, 1, by unfold Hw; omega, ?_, ?_, ?_⟩
    · show (mkNet e L M none).w (e .s) (e (.v i)) = _
      rw [mkNet_w]; simp [wV]
    · show (mkNet e L M (some i)).w (e .s) (e (.v i)) = _
      rw [mkNet_w]; simp [wV]
    · intro x y hxy
      obtain ⟨a, rfl⟩ := e.surjective x
      obtain ⟨b, rfl⟩ := e.surjective y
      show (mkNet e L M (some i)).w (e a) (e b) = (mkNet e L M none).w (e a) (e b)
      rw [mkNet_w, mkNet_w]
      simp only [Equiv.apply_eq_iff_eq] at hxy
      rcases a with _ | i' | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> rcases b with _ | i'' | j' | ⟨j', k'⟩ | ⟨d', r'⟩ | q' <;>
        simp [wV] at hxy ⊢
      · by_cases hi : i = i'' <;> simp_all
      · by_cases hi : i = i' <;> simp_all
  · intro hs; rw [hB] at hs; simp [inB] at hs
  · intro t u hu
    rw [hB] at hu ⊢
    exact inB_mono t hu
  · -- card_le
    let S1 : Finset (V N p h m) :=
      (Finset.univ : Finset (Fin p × Fin (2 ^ h))).image (fun q => V.c q.1 q.2) ∪
      (Finset.univ : Finset (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ)))).image (fun q => V.t q.1 q.2)
    have hsub : B 0 ⊆ S1.image e := by
      intro u hu
      rw [hB] at hu
      rw [Finset.mem_image]
      refine ⟨e.symm u, ?_, by simp⟩
      generalize e.symm u = a at hu
      rcases a with _ | i | j | ⟨j, k⟩ | ⟨d, r⟩ | q <;> simp [inB] at hu
      · simp [S1]
      · simp [S1]
    calc (B 0).card ≤ (S1.image e).card := Finset.card_le_card hsub
      _ ≤ S1.card := Finset.card_image_le
      _ ≤ _ := by
        refine (Finset.card_union_le _ _).trans ?_
        have a1 := (Finset.card_image_le (s := (Finset.univ : Finset (Fin p × Fin (2 ^ h))))
          (f := fun q => (V.c q.1 q.2 : V N p h m)))
        have a2 := (Finset.card_image_le (s := (Finset.univ : Finset (Σ d : Fin (h + 1), Fin (2 ^ (d : ℕ)))))
          (f := fun q => (V.t q.1 q.2 : V N p h m)))
        simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, card_tree] at a1 a2
        rw [pow_succ] at a2
        omega
  · -- inp1
    intro M i v hv
    obtain ⟨a, rfl⟩ := e.surjective v
    rw [hB] at hv
    simp only [Equiv.symm_apply_apply] at hv
    funext u
    show wV L M (some i) (e.symm (e a)) (e.symm u) = _
    simp only [Equiv.symm_apply_apply]
    exact inp_V M M0 _ _ hv _
  · -- nbr
    intro t _ v hv u hu
    rw [hB] at hv
    rw [hB]
    have := nbr_V M0 none t hv hu
    rcases this with h1 | ⟨r, hr⟩
    · exact Or.inl h1
    · refine Or.inr ⟨r, ?_⟩
      simp [hr]
  · intro j
    rw [hB]
    simp [inB]
  · intro M i j d hd
    have := dist_path e M i j ⟨2 ^ h - 1, by omega⟩ hd
    apply Fin.ext
    simp only
    have hM := (M i j).2
    have e1 : d - (2 ^ L + 2 ^ h + 1) = M i j := by simp only at this; omega
    rw [e1]
    exact Nat.mod_eq_of_lt hM

end Row
