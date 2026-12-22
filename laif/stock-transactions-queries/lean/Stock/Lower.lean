import Stock.Defs
import Stock.QModel

/-!
# Theorem 2 (lower bound): `f(t)` needs `Ω(√(n t))` queries, already for `W = 1`

The prices `0, b₀, 0, b₁, …` have `f(t) = min(t, |b|)`. This is proved here. The quantum lower bound for the
threshold function [4] is a hypothesis `BBCMW` about an explicit unitary query model.
-/

namespace Stock

open Finset

/-! ### The encoding: `f(t) = min(t, |b|)` -/

/-- Prices in `{0,1}`, every price equal to `1` sits at an odd day. `J` is the set of days with price `1`. -/
def ones (p : ℕ → ℤ) (n : ℕ) : Finset ℕ := (range n).filter fun d => p d = 1

variable {p : ℕ → ℤ}

/-- Every transaction gains at most `1` and at most the sale price. -/
lemma profit_le (hp : ∀ d, p d = 0 ∨ p d = 1) (n : ℕ) (L : List (ℕ × ℕ)) (hv : Valid n L) :
    profit p L ≤ L.length ∧ profit p L ≤ ((ones p n).card : ℤ) := by
  have key : ∀ L : List (ℕ × ℕ), Valid n L → profit p L ≤ L.length ∧
      profit p L ≤ ((L.map Prod.snd).toFinset ∩ ones p n).card := by
    intro L
    induction L with
    | nil => intro _; simp [profit]
    | cons a L ih =>
      intro hv
      have hv' : Valid n L := by
        refine ⟨?_, fun d hd => hv.2 d (by rw [days_cons]; simp [hd])⟩
        have := hv.1; rw [days_cons] at this
        simpa using (List.pairwise_cons.1 (List.pairwise_cons.1 this).2).2
      obtain ⟨h1, h2⟩ := ih hv'
      have ha : a.2 ∉ L.map Prod.snd := by
        intro h
        obtain ⟨b, hb, hb2⟩ := List.mem_map.1 h
        have := hv.1; rw [days_cons] at this
        have hlt := (List.pairwise_cons.1 (List.pairwise_cons.1 this).2).1 b.2 (by
          rw [mem_days]; exact ⟨b, hb, Or.inr rfl⟩)
        omega
      have hpa : p a.2 - p a.1 ≤ 1 := by rcases hp a.2 with h | h <;> rcases hp a.1 with h' | h' <;> omega
      have hpb : p a.2 - p a.1 ≤ if a.2 ∈ ones p n then 1 else 0 := by
        have hn : a.2 < n := hv.2 _ (by rw [days_cons]; simp)
        by_cases hm : a.2 ∈ ones p n
        · simp [hm]; linarith
        · have : p a.2 = 0 := by
            have := hp a.2
            simp [ones, hn] at hm
            omega
          rcases hp a.1 with h' | h' <;> simp [hm] <;> omega
      simp only [profit, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at *
      refine ⟨by linarith, ?_⟩
      have : (insert a.2 ((L.map Prod.snd).toFinset) ∩ ones p n).card =
          (if a.2 ∈ ones p n then 1 else 0) + ((L.map Prod.snd).toFinset ∩ ones p n).card := by
        split_ifs with hm
        · rw [Finset.insert_inter_of_mem hm, Finset.card_insert_of_notMem]; · ring
          simp [ha]
        · rw [Finset.insert_inter_of_notMem hm]; simp
      simp only [List.toFinset_cons]
      push_cast [this]
      linarith
  obtain ⟨h1, h2⟩ := key L hv
  refine ⟨h1, h2.trans ?_⟩
  exact_mod_cast Finset.card_le_card Finset.inter_subset_right


/-- The transactions `(j - 1, j)` for the days `j` of a list. -/
def pairs (l : List ℕ) : List (ℕ × ℕ) := l.map fun j => (j - 1, j)

lemma days_pairs_pairwise : ∀ l : List ℕ, (∀ j ∈ l, j % 2 = 1) → l.Pairwise (· < ·) →
    (days (pairs l)).Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _ _; simp [pairs, days]
  | cons j l ih =>
    intro hodd hs
    have hj : j % 2 = 1 := hodd j (by simp)
    have ih' := ih (fun i hi => hodd i (by simp [hi])) (List.pairwise_cons.1 hs).2
    have hdays : days (pairs (j :: l)) = (j - 1) :: j :: days (pairs l) := by
      simp [pairs, days]
    rw [hdays]
    refine List.pairwise_cons.2 ⟨?_, List.pairwise_cons.2 ⟨?_, ih'⟩⟩
    · intro d hd
      rcases List.mem_cons.1 hd with rfl | hd
      · omega
      · obtain ⟨a, ha, h⟩ := mem_days.1 hd
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        have := (List.pairwise_cons.1 hs).1 i hi
        have := hodd i (by simp [hi])
        omega
    · intro d hd
      obtain ⟨a, ha, h⟩ := mem_days.1 hd
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
      have := (List.pairwise_cons.1 hs).1 i hi
      have := hodd i (by simp [hi])
      omega

lemma profit_pairs (hev : ∀ d, d % 2 = 0 → p d = 0) (hp : ∀ d, p d = 0 ∨ p d = 1) :
    ∀ l : List ℕ, (∀ j ∈ l, p j = 1 ∧ j % 2 = 1) → profit p (pairs l) = l.length := by
  intro l
  induction l with
  | nil => intro _; simp [profit, pairs]
  | cons j l ih =>
    intro h
    have hj := h j (by simp)
    have := ih (fun i hi => h i (by simp [hi]))
    have h0 : p (j - 1) = 0 := hev _ (by omega)
    simp only [profit, pairs, List.map_cons, List.sum_cons, List.length_cons] at *
    rw [hj.1, h0, this]; push_cast; ring

/-- `f(t) = min (t, |J|)` for prices in `{0,1}` that vanish on even days. -/
theorem fval_eq (hp : ∀ d, p d = 0 ∨ p d = 1) (hev : ∀ d, d % 2 = 0 → p d = 0) (n t : ℕ) :
    fval p n t = min (t : ℤ) (ones p n).card := by
  have hgreat : IsGreatest {v | Attains p n t v} (min (t : ℤ) (ones p n).card) := by
    constructor
    · set l := ((ones p n).sort (· ≤ ·)).take (min t (ones p n).card) with hl
      have hmem : ∀ j ∈ l, j ∈ ones p n := fun j hj =>
        (Finset.mem_sort (· ≤ ·)).1 (List.mem_of_mem_take hj)
      have hodd : ∀ j ∈ l, p j = 1 ∧ j % 2 = 1 := by
        intro j hj
        have := hmem j hj
        simp only [ones, Finset.mem_filter] at this
        refine ⟨this.2, ?_⟩
        by_contra hc
        have := hev j (by omega); omega
      have hlen : l.length = min t (ones p n).card := by
        rw [hl, List.length_take, Finset.length_sort]; simp
      have hsort : l.Pairwise (· < ·) :=
        (((Finset.pairwise_sort (ones p n) (· ≤ ·)).and (Finset.sort_nodup (ones p n) (· ≤ ·))).imp
          (fun h => lt_of_le_of_ne h.1 h.2) |>.sublist (List.take_sublist _ _))
      refine ⟨pairs l, ⟨days_pairs_pairwise l (fun j hj => (hodd j hj).2) hsort, ?_⟩, ?_, ?_⟩
      · intro d hd
        obtain ⟨a, ha, h⟩ := mem_days.1 hd
        obtain ⟨i, hi, rfl⟩ := List.mem_map.1 ha
        have := hmem i hi
        simp only [ones, Finset.mem_filter, Finset.mem_range] at this
        rcases h with rfl | rfl <;> simp <;> omega
      · simp [pairs, hlen]
      · rw [profit_pairs hev hp l hodd, hlen]; push_cast; rfl
    · rintro v ⟨L, hv, hlen, rfl⟩
      obtain ⟨h1, h2⟩ := profit_le hp n L hv
      exact le_min (h1.trans (by exact_mod_cast hlen)) h2
  exact hgreat.csSup_eq


/-! ### The cited lower bound and Theorem 2 -/

/-- The input string seen by an algorithm over the index set `ι` when `ℓ i` names the bit read at index `i`
(`none`: a constant `0`). -/
def bitsOracle {ι : Type} {N : ℕ} (ℓ : ι → Option (Fin N)) (b : Fin N → Bool) : ι → Bool :=
  fun i => match ℓ i with
    | none => false
    | some k => b k

/-- Hamming weight. -/
def wt {N : ℕ} (b : Fin N → Bool) : ℕ := (Finset.univ.filter fun k => b k = true).card

/-- **[4], threshold lower bound.** There is `c > 0` such that every quantum algorithm in the unitary query
model above that decides, with success probability at least `2/3` on every input `b ∈ {0,1}^N`, whether
`|b| ≥ t` (`1 ≤ t ≤ N`) makes at least `c √(t (N - t + 1))` queries. The index register may contain several
indices that read the same bit and indices that read no bit. -/
def BBCMW : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (N t : ℕ), 1 ≤ t → t ≤ N → ∀ (ι W : Type) [Fintype ι] [DecidableEq ι] [Fintype W]
    [DecidableEq W] (ℓ : ι → Option (Fin N)) (T : ℕ) (A : QAlg ι W T Bool),
    (∀ b : Fin N → Bool, 2 / 3 ≤ A.probIn (bitsOracle ℓ b) {decide (t ≤ wt b)}) →
    c * Real.sqrt ((t : ℝ) * ((N : ℝ) - t + 1)) ≤ T

/-- Prices `0/1` read from a string on `n` days. -/
def priceOf {n : ℕ} (b : Fin n → Bool) (d : ℕ) : ℤ := if h : d < n then (if b ⟨d, h⟩ then 1 else 0) else 0

/-- The index map of the encoding `0, b₀, 0, b₁, …`: odd days read a bit, even days read none. -/
def ell (n : ℕ) : Fin n → Option (Fin (n / 2)) := fun d =>
  if h : d.val % 2 = 1 then some ⟨d.val / 2, by omega⟩ else none

lemma ones_card {n : ℕ} (b : Fin (n / 2) → Bool) :
    (ones (priceOf (bitsOracle (ell n) b)) n).card = wt b := by
  unfold wt
  refine Finset.card_bij (fun d hd => (⟨d / 2, ?_⟩ : Fin (n / 2))) ?_ ?_ ?_
  · simp only [ones, Finset.mem_filter, Finset.mem_range, priceOf, bitsOracle, ell] at hd
    obtain ⟨hn, h⟩ := hd
    rw [dif_pos hn] at h
    by_cases ho : d % 2 = 1
    · omega
    · simp [ho] at h
  · intro d hd
    simp only [ones, Finset.mem_filter, Finset.mem_range, priceOf, bitsOracle, ell] at hd ⊢
    obtain ⟨hn, h⟩ := hd
    rw [dif_pos hn] at h
    by_cases ho : d % 2 = 1
    · simpa [ho] using h
    · simp [ho] at h
  · intro d1 hd1 d2 hd2 h
    simp only [ones, Finset.mem_filter, Finset.mem_range, priceOf, bitsOracle, ell] at hd1 hd2
    obtain ⟨hn1, h1⟩ := hd1; obtain ⟨hn2, h2⟩ := hd2
    rw [dif_pos hn1] at h1; rw [dif_pos hn2] at h2
    by_cases ho1 : d1 % 2 = 1 <;> by_cases ho2 : d2 % 2 = 1 <;> simp [ho1, ho2] at h1 h2
    have := congrArg Fin.val h
    simp only at this
    omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    refine ⟨2 * k.val + 1, ?_, ?_⟩
    · simp only [ones, Finset.mem_filter, Finset.mem_range, priceOf, bitsOracle, ell]
      have hk' := k.isLt
      have : 2 * k.val + 1 < n := by omega
      rw [dif_pos this]
      have ho : (2 * k.val + 1) % 2 = 1 := by omega
      simp [ho, show (2 * k.val + 1) / 2 = k.val by omega, hk, this]
    · ext; simp; omega

/-- **Theorem 2 (README).** Assuming the threshold bound [4], every algorithm that computes `f(t)` with
probability at least `2/3` on all price strings in `{0,1}^n` (`W = 1`), for `1 ≤ t ≤ n/4`, makes at least
`c √(n t)` queries, with `c = c₀ / 2` for the constant `c₀` of [4]. -/
theorem lower_bound (h : BBCMW) : ∃ c : ℝ, 0 < c ∧ ∀ (n t : ℕ), 1 ≤ t → 4 * t ≤ n →
    ∀ (W : Type) [Fintype W] [DecidableEq W] (T : ℕ) (A : QAlg (Fin n) W T ℤ),
    (∀ b : Fin n → Bool, 2 / 3 ≤ A.probIn b {fval (priceOf b) n t}) →
    c * Real.sqrt ((n : ℝ) * t) ≤ T := by
  obtain ⟨c, hc, H⟩ := h
  refine ⟨c / 2, by positivity, ?_⟩
  intro n t ht hn W _ _ T A hA
  set N := n / 2 with hN
  have htN : t ≤ N := by omega
  have := H N t ht htN (Fin n) W (ell n) T (A.map fun v => decide ((t : ℤ) ≤ v)) ?_
  · have h1 : (n : ℝ) * t ≤ 4 * ((t : ℝ) * ((N : ℝ) - t + 1)) := by
      have h2 : (n : ℝ) ≤ 2 * N + 1 := by exact_mod_cast (by omega : n ≤ 2 * N + 1)
      have h3 : 2 * (t : ℝ) ≤ N := by exact_mod_cast (by omega : 2 * t ≤ N)
      have h4 : (0 : ℝ) ≤ t := by positivity
      nlinarith
    have h5 : Real.sqrt ((n : ℝ) * t) ≤ 2 * Real.sqrt ((t : ℝ) * ((N : ℝ) - t + 1)) := by
      calc Real.sqrt ((n : ℝ) * t) ≤ Real.sqrt (4 * ((t : ℝ) * ((N : ℝ) - t + 1))) :=
            Real.sqrt_le_sqrt h1
        _ = 2 * Real.sqrt ((t : ℝ) * ((N : ℝ) - t + 1)) := by
            rw [Real.sqrt_mul (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    nlinarith
  · intro b
    have hp : ∀ d, priceOf (bitsOracle (ell n) b) d = 0 ∨ priceOf (bitsOracle (ell n) b) d = 1 := by
      intro d; unfold priceOf; split_ifs <;> simp
    have hev : ∀ d, d % 2 = 0 → priceOf (bitsOracle (ell n) b) d = 0 := by
      intro d hd; unfold priceOf; split_ifs with h1 h2
      · simp [bitsOracle, ell, show ¬ d % 2 = 1 by omega] at h2
      · rfl
      · rfl
    have hf := fval_eq hp hev n t
    rw [ones_card] at hf
    have hsub : ({fval (priceOf (bitsOracle (ell n) b)) n t} : Set ℤ) ⊆
        (fun v => decide ((t : ℤ) ≤ v)) ⁻¹' {decide (t ≤ wt b)} := by
      intro v hv
      simp only [Set.mem_singleton_iff] at hv
      subst hv
      simp only [Set.mem_preimage, Set.mem_singleton_iff, hf]
      simp only [decide_eq_decide, le_min_iff]
      constructor
      · intro h; exact_mod_cast h.2
      · intro h; exact ⟨le_rfl, by exact_mod_cast h⟩
    calc (2 / 3 : ℝ) ≤ A.probIn (bitsOracle (ell n) b) {fval (priceOf (bitsOracle (ell n) b)) n t} :=
          hA _
      _ ≤ A.probIn (bitsOracle (ell n) b) ((fun v => decide ((t : ℤ) ≤ v)) ⁻¹' {decide (t ≤ wt b)}) :=
          A.probIn_mono _ hsub
      _ = _ := (A.probIn_map _ _ _).symm

end Stock
