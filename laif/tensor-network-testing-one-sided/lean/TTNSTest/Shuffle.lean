import Mathlib

/-!
# Uniform rearrangements of a word

Letters lie in a linear order `A`. A word `w : Fin N → A` has a rejecting pattern of order `r`
(`RejL r w`) if it has a strictly decreasing subsequence of length `r + 1`. The quantity
`shuf r w` is the probability that a uniformly random rearrangement `w ∘ σ`, `σ` a permutation of
the positions, has no rejecting pattern.

Main results:
* `shuf_nonneg`, `shuf_le_one`: `shuf r w` is a probability.
* `shuf_perm`: `shuf r (w ∘ τ) = shuf r w`, so `shuf` depends only on the multiset of letters.
* `shuf_le_restrict`: for an injective `ι : Fin M → Fin N`, `shuf r w ≤ shuf r (w ∘ ι)`, so adding
  letters does not increase `shuf`.
* `shuf_groups`: if `w` contains `g` pairwise disjoint groups of `r + 1` positions, each carrying
  pairwise distinct letters, then `shuf r w ≤ (1 - 1 / (r + 1)!) ^ g`.

Content lemmas: `shuf_const` (a constant word never rejects when `r ≥ 1`), `shuf_groups_hyp`
(the hypotheses of `shuf_groups` hold for the word `(1, 0)`) and `shuf_example`
(`shuf 1 (1, 0) = 1 / 2`, so the bound of `shuf_groups` is attained).

The proofs of `shuf_le_restrict` and `shuf_groups` are double counting arguments (`shuf_avg`):
a group of permutations of the letters acts on the arrangements, and in every orbit at most a
fixed number of arrangements has no rejecting pattern.
-/

namespace TTNSTest

open Finset
open scoped Nat
open Classical

variable {A : Type*} [LinearOrder A] {M N : ℕ}

/-- Strictly decreasing subsequence of length `r + 1` in a word over a linear order. -/
def RejL (r : ℕ) (w : Fin N → A) : Prop :=
  ∃ f : Fin (r + 1) → Fin N, StrictMono f ∧ StrictAnti (w ∘ f)

/-- Probability that a uniform rearrangement of `w` has no strictly decreasing subsequence of
length `r + 1`. -/
noncomputable def shuf (r : ℕ) (w : Fin N → A) : ℝ :=
  (#(Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ¬ RejL r (w ∘ σ)) : ℝ) / N !

/-- A pattern in a subsequence is a pattern in the word. -/
lemma RejL.of_comp {r : ℕ} {v : Fin N → A} {e : Fin M → Fin N} (he : StrictMono e)
    (h : RejL r (v ∘ e)) : RejL r v := by
  obtain ⟨f, hf, hv⟩ := h
  exact ⟨e ∘ f, he.comp hf, hv⟩

theorem shuf_nonneg (r : ℕ) (w : Fin N → A) : 0 ≤ shuf r w := by
  unfold shuf; positivity

theorem shuf_le_one (r : ℕ) (w : Fin N → A) : shuf r w ≤ 1 := by
  unfold shuf
  rw [div_le_one (by positivity)]
  have h := Finset.card_le_univ (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ¬ RejL r (w ∘ σ))
  rw [Fintype.card_perm, Fintype.card_fin] at h
  exact_mod_cast h

/-- Left multiplication is a bijection of the permutations. -/
lemma shuf_card_mul_left (T : Finset (Equiv.Perm (Fin N))) (τ : Equiv.Perm (Fin N)) :
    #(Finset.univ.filter fun σ => τ * σ ∈ T) = #T := by
  refine Finset.card_nbij' (fun σ => τ * σ) (fun σ => τ⁻¹ * σ) ?_ ?_ ?_ ?_ <;>
    intro σ hσ <;> simp_all

theorem shuf_perm (r : ℕ) (w : Fin N → A) (τ : Equiv.Perm (Fin N)) :
    shuf r (w ∘ τ) = shuf r w := by
  unfold shuf
  congr 2
  rw [← shuf_card_mul_left
    (Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ¬ RejL r (w ∘ σ)) τ]
  congr 1
  ext σ
  simp [Function.comp_assoc]

/-- Double counting: if a family `phi` of permutations, composed on the left with any fixed
arrangement, meets `T` at most `B` times, then `#T * |H| ≤ B * N!`. -/
lemma shuf_avg {H : Type*} [Fintype H] (phi : H → Equiv.Perm (Fin N))
    (T : Finset (Equiv.Perm (Fin N))) (B : ℕ)
    (hB : ∀ σ, #(Finset.univ.filter fun h => phi h * σ ∈ T) ≤ B) :
    #T * Fintype.card H ≤ B * N ! := by
  calc #T * Fintype.card H = ∑ h : H, #(Finset.univ.filter fun σ => phi h * σ ∈ T) := by
        rw [Finset.sum_congr rfl (fun h _ => shuf_card_mul_left T (phi h)), Finset.sum_const,
          Finset.card_univ, smul_eq_mul, mul_comm]
    _ = ∑ σ : Equiv.Perm (Fin N), #(Finset.univ.filter fun h => phi h * σ ∈ T) := by
        simp only [Finset.card_filter]
        exact Finset.sum_comm
    _ ≤ ∑ _σ : Equiv.Perm (Fin N), B := Finset.sum_le_sum fun σ _ => hB σ
    _ = B * N ! := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, smul_eq_mul,
          mul_comm]

/-- The positions that a permutation assigns to the letters `ι`, in increasing order. -/
lemma exists_positions (ι : Fin M → Fin N) (hι : Function.Injective ι)
    (σ : Equiv.Perm (Fin N)) :
    ∃ e : Fin M → Fin N, StrictMono e ∧ ∃ π : Equiv.Perm (Fin M), ∀ k, σ (e k) = ι (π k) := by
  obtain ⟨s, hs, hmem⟩ : ∃ s : Finset (Fin N), s.card = M ∧ ∀ x ∈ s, σ x ∈ Set.range ι := by
    refine ⟨(Finset.univ.map ⟨ι, hι⟩).map σ.symm.toEmbedding, by simp, ?_⟩
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_map.mp hy
    exact ⟨a, by simp⟩
  choose π0 hπ0 using fun k => hmem _ (s.orderEmbOfFin_mem hs k)
  have inj : Function.Injective π0 := by
    intro k k' h
    have : σ (s.orderEmbOfFin hs k) = σ (s.orderEmbOfFin hs k') := by rw [← hπ0, ← hπ0, h]
    exact (s.orderEmbOfFin hs).injective (σ.injective this)
  exact ⟨s.orderEmbOfFin hs, (s.orderEmbOfFin hs).strictMono,
    Equiv.ofBijective π0 (Finite.injective_iff_bijective.mp inj), fun k => (hπ0 k).symm⟩

/-- A permutation of the letters `ι`, extended by the identity. -/
noncomputable def liftPerm {α : Type*} (ι : α → Fin N) (hι : Function.Injective ι)
    (ρ : Equiv.Perm α) : Equiv.Perm (Fin N) :=
  ρ.extendDomain (Equiv.ofInjective ι hι)

lemma liftPerm_apply {α : Type*} (ι : α → Fin N) (hι : Function.Injective ι)
    (ρ : Equiv.Perm α) (a : α) : liftPerm ι hι ρ (ι a) = ι (ρ a) :=
  Equiv.Perm.extendDomain_apply_image ρ (Equiv.ofInjective ι hι) a

/-- Adding letters does not increase `shuf`: the relative order of the letters `ι` under a
uniform rearrangement is uniform. -/
theorem shuf_le_restrict (r : ℕ) (w : Fin N → A) (ι : Fin M → Fin N)
    (hι : Function.Injective ι) : shuf r w ≤ shuf r (w ∘ ι) := by
  have hB : ∀ σ : Equiv.Perm (Fin N),
      #(Finset.univ.filter fun ρ : Equiv.Perm (Fin M) => liftPerm ι hι ρ * σ ∈
        Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ¬ RejL r (w ∘ σ)) ≤
      #(Finset.univ.filter fun π : Equiv.Perm (Fin M) => ¬ RejL r ((w ∘ ι) ∘ π)) := by
    intro σ
    obtain ⟨e, he, π, hπ⟩ := exists_positions ι hι σ
    refine Finset.card_le_card_of_injOn (fun ρ => ρ * π) ?_ ?_
    · intro ρ hρ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hρ ⊢
      intro hR
      apply hρ
      apply RejL.of_comp he
      have hfun : (w ∘ ⇑(liftPerm ι hι ρ * σ)) ∘ e = (w ∘ ι) ∘ ⇑(ρ * π) := by
        funext k
        simp only [Function.comp_apply, Equiv.Perm.coe_mul]
        rw [hπ k, liftPerm_apply]
      rw [hfun]
      exact hR
    · intro a _ b _ hab
      exact mul_right_cancel hab
  have key := shuf_avg (liftPerm ι hι) _ _ hB
  rw [Fintype.card_perm, Fintype.card_fin] at key
  unfold shuf
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast key

/-- An injective word has a rearrangement into strictly decreasing order. -/
lemma exists_perm_strictAnti {n : ℕ} (L : Fin n → A) (hL : Function.Injective L) :
    ∃ τ : Equiv.Perm (Fin n), StrictAnti (L ∘ τ) :=
  ⟨Tuple.sortDesc L, (Tuple.antitone_sortDesc L).strictAnti_of_injective
    (hL.comp (Tuple.sortDesc L).injective)⟩

/-- Independent permutations inside `g` disjoint groups of positions `G i`. -/
noncomputable def grpPerm {g n : ℕ} (G : Fin g → Fin n → Fin N)
    (hG : Function.Injective (fun p : Fin g × Fin n => G p.1 p.2))
    (h : Fin g → Equiv.Perm (Fin n)) : Equiv.Perm (Fin N) :=
  liftPerm _ hG (Equiv.prodShear (Equiv.refl (Fin g)) h)

lemma grpPerm_apply {g n : ℕ} (G : Fin g → Fin n → Fin N)
    (hG : Function.Injective (fun p : Fin g × Fin n => G p.1 p.2))
    (h : Fin g → Equiv.Perm (Fin n)) (i : Fin g) (j : Fin n) :
    grpPerm G hG h (G i j) = G i (h i j) :=
  liftPerm_apply _ hG _ (i, j)

/-- `g` disjoint groups of `r + 1` positions with pairwise distinct letters in each group give
`shuf r w ≤ (1 - 1 / (r + 1)!) ^ g`: the relative orders of the groups are independent and
uniform, and a group in decreasing order of its letters is a rejecting pattern. -/
theorem shuf_groups (r : ℕ) (w : Fin N → A) {g : ℕ} (G : Fin g → Fin (r + 1) → Fin N)
    (hG : Function.Injective (fun p : Fin g × Fin (r + 1) => G p.1 p.2))
    (hw : ∀ i, Function.Injective (w ∘ G i)) :
    shuf r w ≤ (1 - 1 / ((r + 1)! : ℝ)) ^ g := by
  have hB : ∀ σ : Equiv.Perm (Fin N),
      #(Finset.univ.filter fun h : Fin g → Equiv.Perm (Fin (r + 1)) => grpPerm G hG h * σ ∈
        Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ¬ RejL r (w ∘ σ)) ≤
      ((r + 1)! - 1) ^ g := by
    intro σ
    choose e he π hπ using fun i => exists_positions (G i) (hw i).of_comp σ
    choose τ hτ using fun i => exists_perm_strictAnti (w ∘ G i) (hw i)
    calc _ ≤ #(Fintype.piFinset fun i => Finset.univ.erase (τ i * (π i)⁻¹)) := by
          apply Finset.card_le_card
          intro h hh
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh
          rw [Fintype.mem_piFinset]
          intro i
          rw [Finset.mem_erase]
          refine ⟨fun hi => hh ?_, Finset.mem_univ _⟩
          apply RejL.of_comp (he i)
          have hfun : (w ∘ ⇑(grpPerm G hG h * σ)) ∘ e i = (w ∘ G i) ∘ ⇑(τ i) := by
            funext k
            simp only [Function.comp_apply, Equiv.Perm.coe_mul]
            rw [hπ i k, grpPerm_apply, hi, Equiv.Perm.coe_mul, Function.comp_apply,
              Equiv.Perm.inv_def, Equiv.symm_apply_apply]
          rw [hfun]
          exact ⟨id, strictMono_id, hτ i⟩
      _ = ((r + 1)! - 1) ^ g := by
          rw [Fintype.card_piFinset]
          simp [Finset.card_erase_of_mem, Fintype.card_perm]
  have key := shuf_avg (grpPerm G hG) _ _ hB
  rw [Fintype.card_fun, Fintype.card_perm, Fintype.card_fin, Fintype.card_fin] at key
  have hk1 : 1 ≤ (r + 1)! := Nat.factorial_pos _
  have hN : (0 : ℝ) < N ! := by positivity
  have hk : (0 : ℝ) < (r + 1)! := by positivity
  have keyR := (Nat.cast_le (α := ℝ)).mpr key
  push_cast [Nat.cast_sub hk1] at keyR
  unfold shuf
  rw [div_le_iff₀ hN, one_sub_div hk.ne', div_pow, div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  linarith

/-- A word with all letters equal has no strictly decreasing subsequence of length at least 2. -/
lemma not_rejL_of_const {r : ℕ} (hr : 0 < r) (v : Fin N → A) (hv : ∀ i j, v i = v j) :
    ¬ RejL r v := by
  rintro ⟨f, -, hf⟩
  have h01 : (⟨0, by omega⟩ : Fin (r + 1)) < ⟨1, by omega⟩ := Fin.mk_lt_mk.mpr Nat.one_pos
  exact ne_of_lt (hf h01) (hv _ _)

/-- A constant word never rejects for `r ≥ 1`. -/
theorem shuf_const {r : ℕ} (hr : 0 < r) (a : A) : shuf r (fun _ : Fin N => a) = 1 := by
  unfold shuf
  rw [Finset.filter_true_of_mem (fun σ _ => not_rejL_of_const hr _ (fun _ _ => rfl)),
    Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  exact div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))

/-- For words of length 2, a rejecting pattern of order 1 is a strict descent. -/
lemma rejL_two {v : Fin 2 → A} : RejL 1 v ↔ v 1 < v 0 := by
  constructor
  · rintro ⟨f, hf, hv⟩
    have h01 : (f 0).val < (f 1).val := hf (show (0 : Fin 2) < 1 by decide)
    have h1 := (f 1).isLt
    have e0 : f 0 = 0 := Fin.ext (by show (f 0).val = 0; omega)
    have e1 : f 1 = 1 := Fin.ext (by show (f 1).val = 1; omega)
    have := hv (show (0 : Fin 2) < 1 by decide)
    simpa [e0, e1] using this
  · intro h
    refine ⟨id, strictMono_id, fun i j hij => ?_⟩
    have hij' : i.val < j.val := hij
    have hj := j.isLt
    have hi : i = 0 := Fin.ext (by show i.val = 0; omega)
    have hj' : j = 1 := Fin.ext (by show j.val = 1; omega)
    subst hi hj'
    exact h

/-- The hypotheses of `shuf_groups` hold for the word `(1, 0)` with one group. -/
theorem shuf_groups_hyp :
    Function.Injective (fun p : Fin 1 × Fin 2 => (fun _ j => j : Fin 1 → Fin 2 → Fin 2) p.1 p.2) ∧
    ∀ i, Function.Injective ((![1, 0] : Fin 2 → Fin 2) ∘ (fun _ j => j : Fin 1 → Fin 2 → Fin 2) i) := by
  have hinj : Function.Injective (![1, 0] : Fin 2 → Fin 2) := by decide
  exact ⟨fun p q hpq => Prod.ext (Subsingleton.elim _ _) hpq, fun _ => hinj⟩

/-- `shuf 1 (1, 0) = 1 / 2`: the bound of `shuf_groups` with `g = 1`, `r = 1` is attained. -/
theorem shuf_example : shuf 1 (![1, 0] : Fin 2 → Fin 2) = 1 / 2 := by
  apply le_antisymm
  · exact (shuf_groups 1 _ (fun _ j => j) shuf_groups_hyp.1 shuf_groups_hyp.2).trans_eq
      (by norm_num [Nat.factorial])
  · have hmem : Equiv.swap (0 : Fin 2) 1 ∈ (Finset.univ.filter fun σ : Equiv.Perm (Fin 2) =>
        ¬ RejL 1 ((![1, 0] : Fin 2 → Fin 2) ∘ σ)) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, rejL_two]
      decide
    have hc : (1 : ℝ) ≤ #(Finset.univ.filter fun σ : Equiv.Perm (Fin 2) =>
        ¬ RejL 1 ((![1, 0] : Fin 2 → Fin 2) ∘ σ)) := by
      exact_mod_cast Finset.card_pos.mpr ⟨_, hmem⟩
    have h2 : ((2 : ℕ)! : ℝ) = 2 := by norm_num [Nat.factorial]
    unfold shuf
    rw [h2]
    linarith

#print axioms shuf_perm
#print axioms shuf_le_restrict
#print axioms shuf_groups
#print axioms shuf_const
#print axioms shuf_example

end TTNSTest
