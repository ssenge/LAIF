import Mathlib
import U01C3_Sieve
import U01C3_Cost

/-!
# The `k`-path sieve: success probability and search cost
-/

open Finset

namespace U01C3

open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}

/-- The fraction of non-roots of `q` among all points of `F^n`. -/
noncomputable def nonrootFrac {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) : ℚ :=
  (((Fintype.piFinset fun _ : Fin n => (univ : Finset F)).filter
    (fun b => MvPolynomial.eval b q ≠ 0)).card : ℚ) / (Fintype.card F : ℚ) ^ n

/-- The success probability of a random point of the variables occurring in `p`. -/
theorem exists_rep {σ : Type*} {F : Type*} [Field F] [Fintype F] (p : MvPolynomial σ F) :
    ∃ r : ℚ, ∃ (n : ℕ) (ι : Fin n → σ) (q : MvPolynomial (Fin n) F),
      Function.Injective ι ∧ p = MvPolynomial.rename ι q ∧ r = nonrootFrac q := by
  obtain ⟨n, ι, hι, q, hq⟩ := MvPolynomial.exists_fin_rename p
  exact ⟨_, n, ι, q, hι, hq, rfl⟩

/-- The probability that a uniformly random point of the occurring variables is not a root. -/
noncomputable def succProb {σ : Type*} {F : Type*} [Field F] [Fintype F]
    (p : MvPolynomial σ F) : ℚ := Classical.choose (exists_rep p)

theorem succProb_nonneg {σ : Type*} {F : Type*} [Field F] [Fintype F] (p : MvPolynomial σ F) :
    0 ≤ succProb p := by
  obtain ⟨n, ι, q, -, -, h⟩ := Classical.choose_spec (exists_rep p)
  unfold succProb; rw [h]; unfold nonrootFrac; positivity

theorem succProb_zero {σ : Type*} {F : Type*} [Field F] [Fintype F] (p : MvPolynomial σ F)
    (hp : p = 0) : succProb p = 0 := by
  obtain ⟨n, ι, q, hι, hq, h⟩ := Classical.choose_spec (exists_rep p)
  unfold succProb; rw [h]
  have : q = 0 := by
    apply MvPolynomial.rename_injective ι hι
    rw [← hq, hp, map_zero]
  subst this
  simp [nonrootFrac]


theorem totalDegree_le_rename' {σ : Type*} {F : Type*} [Field F] {n : ℕ} {ι : Fin n → σ}
    (hι : Function.Injective ι) (q : MvPolynomial (Fin n) F) :
    q.totalDegree ≤ (MvPolynomial.rename ι q).totalDegree := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [MvPolynomial.eq_C_of_isEmpty q]
    simp
  · haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨g, hg⟩ := hι.hasLeftInverse
    have hq : q = MvPolynomial.rename g (MvPolynomial.rename ι q) := by
      rw [MvPolynomial.rename_rename]
      have : g ∘ ι = id := funext hg
      rw [this, MvPolynomial.rename_id]; rfl
    calc q.totalDegree = (MvPolynomial.rename g (MvPolynomial.rename ι q)).totalDegree :=
          congrArg _ hq
      _ ≤ _ := MvPolynomial.totalDegree_rename_le _ _

theorem nonrootFrac_ge_half {F : Type*} [Field F] [Fintype F] {n : ℕ}
    (q : MvPolynomial (Fin n) F) (hq : q ≠ 0) (hd : 2 * q.totalDegree ≤ Fintype.card F) :
    (1 / 2 : ℚ) ≤ nonrootFrac q := by
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hq (univ : Finset F)
  have hcard : (0 : ℚ≥0) < ((univ : Finset F).card : ℚ≥0) := by
    simp only [Finset.card_univ]; exact_mod_cast Fintype.card_pos
  have hpow : (0 : ℚ≥0) < ((univ : Finset F).card : ℚ≥0) ^ n := by positivity
  rw [div_le_iff₀ hpow] at hsz
  have hdq : (q.totalDegree : ℚ≥0) / ((univ : Finset F).card : ℚ≥0) ≤ 1 / 2 := by
    rw [div_le_iff₀ hcard]
    have : 2 * q.totalDegree ≤ Fintype.card F := hd
    have h2 : (2 : ℚ≥0) * q.totalDegree ≤ Fintype.card F := by exact_mod_cast this
    simp only [Finset.card_univ]
    calc (q.totalDegree : ℚ≥0) = (1 / 2) * (2 * q.totalDegree) := by ring
      _ ≤ (1 / 2) * (Fintype.card F) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have h1 := hsz.trans (mul_le_mul_of_nonneg_right hdq (le_of_lt hpow))
  simp only [Finset.card_univ] at h1
  have h3 : ((((Fintype.piFinset fun _ : Fin n => (univ : Finset F)).filter
      (fun b => MvPolynomial.eval b q = 0)).card : ℚ)) ≤ (1 / 2) * (Fintype.card F : ℚ) ^ n := by
    exact_mod_cast h1
  have htot : (((Fintype.piFinset fun _ : Fin n => (univ : Finset F)).card : ℕ) : ℚ)
      = (Fintype.card F : ℚ) ^ n := by
    rw [Fintype.card_piFinset]; simp
  have hsplit := Finset.card_filter_add_card_filter_not (s := Fintype.piFinset
    fun _ : Fin n => (univ : Finset F)) (fun b => MvPolynomial.eval b q = 0)
  have hsplit' : (((Fintype.piFinset fun _ : Fin n => (univ : Finset F)).filter
      (fun b => MvPolynomial.eval b q = 0)).card : ℚ) + (((Fintype.piFinset
        fun _ : Fin n => (univ : Finset F)).filter
      (fun b => ¬ MvPolynomial.eval b q = 0)).card : ℚ) = (Fintype.card F : ℚ) ^ n := by
    rw [← htot, ← hsplit]; push_cast; ring
  unfold nonrootFrac
  have hposF : (0 : ℚ) < (Fintype.card F : ℚ) ^ n := by
    have : 0 < Fintype.card F := Fintype.card_pos
    positivity
  rw [le_div_iff₀ hposF]
  linarith

theorem succProb_ge_half {σ : Type*} {F : Type*} [Field F] [Fintype F] (p : MvPolynomial σ F)
    (hp : p ≠ 0) (hd : 2 * p.totalDegree ≤ Fintype.card F) : (1 / 2 : ℚ) ≤ succProb p := by
  obtain ⟨n, ι, q, hι, hq, h⟩ := Classical.choose_spec (exists_rep p)
  unfold succProb; rw [h]
  have hq0 : q ≠ 0 := by rintro rfl; apply hp; rw [hq]; simp
  apply nonrootFrac_ge_half q hq0
  have := totalDegree_le_rename' hι q
  rw [← hq] at this
  omega


/-- Soundness for the success probability: with no `k`-path, every run fails. -/
theorem kpath_sound (F : Type*) [Field F] [Fintype F] [CharP F 2] (G : SimpleGraph V)
    (hno : ¬ HasKPath G k) (k1 l2 : ℕ) (s : V) (V1 : Finset V) :
    succProb (Rpoly F G s V1 k k1 l2) = 0 :=
  succProb_zero _ (sieve_sound F G hno s V1 k1 l2)

/-- The average over a uniformly random start vertex and a uniformly random partition of the
success probability of a random point. -/
noncomputable def avgSucc (F : Type*) [Field F] [Fintype F] (G : SimpleGraph V) (k k1 l2 : ℕ) :
    ℚ := (∑ s : V, ∑ V1 : Finset V, succProb (Rpoly F G s V1 k k1 l2)) /
      ((Fintype.card V : ℚ) * 2 ^ Fintype.card V)

theorem avgSucc_zero (F : Type*) [Field F] [Fintype F] [CharP F 2] (G : SimpleGraph V)
    (hno : ¬ HasKPath G k) (k1 l2 : ℕ) : avgSucc F G k k1 l2 = 0 := by
  unfold avgSucc
  simp [kpath_sound F G hno k1 l2]

/-- Completeness for the average: if `G` has a path `π` with `k` vertices, then the average
success probability is at least `(1 / (2 n)) * C(k1+1, k-k1-l2) C(k-k1-1, l2) / 2^k`. -/
theorem avgSucc_ge (F : Type*) [Field F] [Fintype F] [CharP F 2] (G : SimpleGraph V)
    (π : Fin k → V) (hπ : Function.Injective π) (hadj : ∀ i ∈ Steps k, G.Adj (π i) (π (nx i)))
    (hk : 1 ≤ k) (k1 l2 : ℕ) (hk1 : k1 + 1 ≤ k)
    (hF : 2 * (k - 1 + k1 + l2) ≤ Fintype.card F) :
    (1 / 2 : ℚ) * ((((k1 + 1).choose (k - k1 - l2) * (k - k1 - 1).choose l2 : ℕ) : ℚ) / 2 ^ k)
        / (Fintype.card V : ℚ) ≤ avgSucc F G k k1 l2 := by
  have hnk : k ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_injective π hπ
  set s0 : V := π ⟨0, hk⟩ with hs0
  have hadm : ∀ V1 ∈ admSets π k1 l2, AdmPath G s0 V1 k k1 l2 := by
    intro V1 hV1
    simp only [admSets, mem_filter, mem_univ, true_and] at hV1
    refine ⟨π, hπ, ⟨fun i hi => ?_, hadj⟩, hV1.1, hV1.2⟩
    have : i = ⟨0, hk⟩ := Fin.ext hi
    rw [this]
  have hhalf : ∀ V1 ∈ admSets π k1 l2, (1 / 2 : ℚ) ≤ succProb (Rpoly F G s0 V1 k k1 l2) := by
    intro V1 hV1
    apply succProb_ge_half
    · exact Rpoly_ne_zero F G s0 V1 k k1 l2 (hadm V1 hV1)
    · have := totalDegree_Rpoly_le F G s0 V1 k k1 l2
      omega
  have h1 : (1 / 2 : ℚ) * ((admSets π k1 l2).card : ℚ) ≤
      ∑ V1 : Finset V, succProb (Rpoly F G s0 V1 k k1 l2) := by
    calc (1 / 2 : ℚ) * ((admSets π k1 l2).card : ℚ)
        = ∑ _V1 ∈ admSets π k1 l2, (1 / 2 : ℚ) := by simp [mul_comm]
      _ ≤ ∑ V1 ∈ admSets π k1 l2, succProb (Rpoly F G s0 V1 k k1 l2) :=
          Finset.sum_le_sum hhalf
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun V1 _ _ => succProb_nonneg _)
  have h2 : ∑ V1 : Finset V, succProb (Rpoly F G s0 V1 k k1 l2) ≤
      ∑ s : V, ∑ V1 : Finset V, succProb (Rpoly F G s V1 k k1 l2) :=
    Finset.single_le_sum (f := fun s : V => ∑ V1 : Finset V, succProb (Rpoly F G s V1 k k1 l2))
      (fun s _ => Finset.sum_nonneg fun V1 _ => succProb_nonneg _) (Finset.mem_univ s0)
  have hcard := card_admSets_closed hπ k1 l2 hk1
  rw [admSets] at hcard
  unfold avgSucc
  have hn : (0 : ℚ) < Fintype.card V := by
    have : 0 < Fintype.card V := by omega
    exact_mod_cast this
  rw [le_div_iff₀ (by positivity)]
  have e : ((admSets π k1 l2).card : ℚ) = 2 ^ (Fintype.card V - k) *
      (((k1 + 1).choose (k - k1 - l2) * (k - k1 - 1).choose l2 : ℕ) : ℚ) := by
    unfold admSets; rw [hcard]; push_cast; ring
  have hp : (2 : ℚ) ^ Fintype.card V = 2 ^ (Fintype.card V - k) * 2 ^ k := by
    rw [← pow_add]; congr 1; omega
  rw [hp]
  have := h1.trans h2
  rw [e] at this
  have h2k : (0 : ℚ) < 2 ^ k := by positivity
  calc (1 / 2 : ℚ) * (((((k1 + 1).choose (k - k1 - l2) * (k - k1 - 1).choose l2 : ℕ) : ℚ)) / 2 ^ k)
          / (Fintype.card V : ℚ) * ((Fintype.card V : ℚ) * (2 ^ (Fintype.card V - k) * 2 ^ k))
      = (1 / 2 : ℚ) * (2 ^ (Fintype.card V - k) *
          (((k1 + 1).choose (k - k1 - l2) * (k - k1 - 1).choose l2 : ℕ) : ℚ)) := by
        field_simp
    _ ≤ _ := this


/-- The main statement for the `k`-path problem in undirected graphs, `k = 6t + ρ ≥ 6`,
with `k1 = 3t + ⌈ρ/2⌉` vertices in `V1`, `l2 = t` steps inside `V2`, and `L = k1 + l2`:

* if `G` has no `k`-path then every run polynomial is zero and the average success probability
  is zero;
* if `G` has a `k`-path then the average success probability is at least `P / (2 n)` with
  `P = Q / 2^k`, `Q = C(k1+1, k-k1-l2) C(k-k1-1, l2)`, and for every search with a number of marked
  points `tm` among `N` points with `4 tm ≤ 3 N` and `avg ≤ tm / N`, the number of iterations
  times `2^L` is at most `10 C √n (3t+1) (8/3)^{k/2}`, whenever the expected number of iterations
  of the search for an unknown number of marked points is at most `C √(N/t)`. -/
theorem kpath_C3 (F : Type*) [Field F] [Fintype F] [CharP F 2] (G : SimpleGraph V)
    {iters : ℕ → ℕ → ℝ} {C : ℝ} (hB : SearchBound iters C) (hC : 0 ≤ C)
    (t ρ : ℕ) (hρ : ρ < 6) (ht : 1 ≤ t)
    (hF : 2 * (6 * t + ρ - 1 + (3 * t + aOf ρ) + t) ≤ Fintype.card F) :
    (¬ HasKPath G (6 * t + ρ) →
      (∀ (s : V) (V1 : Finset V), Rpoly F G s V1 (6 * t + ρ) (3 * t + aOf ρ) t = 0) ∧
      avgSucc F G (6 * t + ρ) (3 * t + aOf ρ) t = 0) ∧
    (HasKPath G (6 * t + ρ) →
      (1 / 2 : ℝ) * Pprob t ρ / (Fintype.card V : ℝ) ≤
        (avgSucc F G (6 * t + ρ) (3 * t + aOf ρ) t : ℝ) ∧
      ∀ N tm : ℕ, 0 < tm → 4 * tm ≤ 3 * N →
        (avgSucc F G (6 * t + ρ) (3 * t + aOf ρ) t : ℝ) ≤ (tm : ℝ) / N →
        iters N tm * 2 ^ (4 * t + aOf ρ) ≤
          10 * C * Real.sqrt (Fintype.card V) * (3 * (t : ℝ) + 1) *
            Real.sqrt ((8 / 3) ^ (6 * t + ρ))) := by
  refine ⟨fun hno => ⟨fun s V1 => sieve_sound F G hno s V1 _ _,
    avgSucc_zero F G hno _ _⟩, fun hk => ?_⟩
  obtain ⟨π, hπ, hadj⟩ := hk
  have hk1 : 3 * t + aOf ρ + 1 ≤ 6 * t + ρ := by unfold aOf; omega
  have hge := avgSucc_ge F G π hπ hadj (by omega) (3 * t + aOf ρ) t hk1 hF
  have hQ : (((3 * t + aOf ρ + 1).choose (6 * t + ρ - (3 * t + aOf ρ) - t) *
      (6 * t + ρ - (3 * t + aOf ρ) - 1).choose t : ℕ) : ℝ) = Qnum t ρ := by
    rw [Qnum_eq]
  have hn : 0 < Fintype.card V := by
    have := Fintype.card_le_of_injective π hπ
    simp at this; omega
  have hnR : (0 : ℝ) < Fintype.card V := by exact_mod_cast hn
  have hge' : (1 / 2 : ℝ) * Pprob t ρ / (Fintype.card V : ℝ) ≤
      (avgSucc F G (6 * t + ρ) (3 * t + aOf ρ) t : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 hge
    push_cast at h
    unfold Pprob
    rw [← hQ]
    simpa [mul_div_assoc] using h
  refine ⟨hge', fun N tm hm h34 hfr => ?_⟩
  apply search_cost hB hC t ρ hρ ht (Fintype.card V) hn N tm hm h34
  have hP := Pprob_pos t ρ hρ ht
  calc Pprob t ρ / (4 * (Fintype.card V : ℝ)) ≤ (1 / 2 : ℝ) * Pprob t ρ / (Fintype.card V : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hnR]; nlinarith
    _ ≤ _ := hge'
    _ ≤ _ := hfr

end U01C3
