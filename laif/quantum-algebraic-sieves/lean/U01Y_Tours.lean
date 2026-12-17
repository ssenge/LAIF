import U01Y_Run

/-!
Lean: cost model with named primitive costs.
The primitives are summand evaluation, addition, zero testing,
interpolation, fixed size partition decoding, reflection and register widths.
-/

namespace U01Y
noncomputable section
open Finset U01CM U01C2 U01C8
open scoped Classical

structure FieldData (n w : ℕ) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [char : CharP F 2]
  g : Fˣ
  size : Fintype.card F = 2 ^ Nat.clog 2 (fieldMin n w)
  generator : orderOf g = Fintype.card F - 1

attribute [instance] FieldData.field FieldData.finite FieldData.char

theorem field_exists (n w : ℕ) : Nonempty (FieldData n w) := by
  have hk : Nat.clog 2 (fieldMin n w) ≠ 0 :=
    (Nat.clog_pos (by norm_num) (by unfold fieldMin; omega)).ne'
  obtain ⟨F, f, fi, ch, g, hq, hg⟩ := exists_field _ hk
  exact ⟨{ F := F, field := f, finite := fi, char := ch, g := g, size := hq, generator := hg }⟩

def data (n w : ℕ) := Classical.choice (field_exists n w)

abbrev Coeff (n v : ℕ) := Finset (Fin n) → ℕ → MvPolynomial (Fin v) (ZMod 2)
variable {n v w : ℕ} [NeZero n]

/-- [1, Lemma 9 and Section 5]. Coefficients of the labelled cycle
sum, graded by weight and of total degree at most n in the edge variables. -/
def TourSieve (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ)
    (p : Coeff n v) : Prop := SieveCoeffs G ℓ w v p

def splits (n : ℕ) := (univ : Finset (Fin n)).powersetCard (nOne n)

def below (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (W : ℕ) : Prop :=
  ∃ e, IsTour G e ∧ tourWt ℓ e ≤ W

def tourTest (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ)
    (p : Coeff n v) (W : ℕ) : Test :=
  if 6 ≤ n then
    pack (splits n ×ˢ univ) (marked (data n w).g p w W)
  else direct (below G ℓ W)

theorem tour_promise {G : SimpleGraph (Fin n)} {ℓ : Fin n → Fin n → ℕ} {p : Coeff n v}
    (hc : TourSieve G ℓ w p) (W : ℕ) (hW : W ≤ w) :
    Promise (tourTest G ℓ w p W) (cycle n).P (below G ℓ W) := by
  unfold tourTest cycle
  by_cases hn : 6 ≤ n
  · simp only [if_pos hn]
    let d := data n w
    have hsize : fieldMin n w ≤ Fintype.card d.F := by
      rw [d.size]; exact Nat.le_pow_clog (by norm_num) _
    unfold fieldMin at hsize
    have hN : w < Fintype.card d.F - 1 := by omega
    have hs : SieveCoeffs G ℓ w v p := hc
    constructor
    · intro hno
      have he := marked_empty hs d.g d.generator hN W (by omega)
        (fun e he => lt_of_not_ge fun hw => hno ⟨e, he, hw⟩)
      change (pack (splits n ×ˢ univ) (marked d.g p w W)).marks = ∅
      rw [he]; exact pack_empty _
    · rintro ⟨e, he, hw⟩
      set S := univ.filter (fun s : Finset (Fin n) => Admissible e s) with hSdef
      have hd : (splits n).card = n.choose (nOne n) := by simp [splits]
      have hpos : 0 < n.choose (nOne n) := Nat.choose_pos (by unfold nOne; omega)
      have hS : Pn n * (splits n).card ≤ (S.card : ℝ) := by
        have hcnt := admissible_count_vertices n hn e
        rw [hd, Pn, div_mul_cancel₀ _ (by positivity)]
        apply Nat.cast_le.mpr
        refine hcnt.trans (le_of_eq ?_)
        apply congrArg Finset.card
        rw [hSdef]
        unfold Admissible
        congr!
      refine fiber_density (splits n) S (marked d.g p w W)
        (card_pos.mp (by rw [hd]; exact hpos)) ?_ (Pn_pos n hn).le hS ?_
      · intro x hx
        simp only [marked, mem_filter, mem_univ, true_and] at hx
        exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, hx.1⟩, mem_univ _⟩
      · intro s hs'
        have ha : Admissible e s := by simpa only [hSdef, mem_filter, mem_univ, true_and] using hs'
        have hex : ∃ j ≤ W, p s j ≠ 0 :=
          ⟨tourWt ℓ e, hw, hs.complete s _ ⟨e, he, rfl, ha⟩⟩
        have hcnt := gammaW_count d.g d.generator (p s) w W hN (by omega)
          (hs.support s) (hs.deg s) hex (by omega)
        have hsplit := card_filter_add_card_filter_not
          (s := (univ : Finset (Fin (v + 1) → d.F))) (fun f => gammaW d.g (p s) w W f = 0)
        have heq : (univ.filter fun f => (s, f) ∈ marked d.g p w W) =
            (univ.filter fun f => ¬ gammaW d.g (p s) w W f = 0) := by
          ext f; simp [marked, ha.1]
        rw [heq]
        rw [card_univ, Fintype.card_fun, Fintype.card_fin] at hsplit
        rw [Fintype.card_fun, Fintype.card_fin]
        omega
  · simp only [if_neg hn]
    exact direct_promise _

/-- At zero weight the threshold sum is a single unweighted evaluation. -/
theorem unweighted {G : SimpleGraph (Fin n)} {p : Coeff n v}
    (hc : TourSieve G (fun _ _ => 0) 0 p) (s : Finset (Fin n))
    (x : Fin (v + 1) → (data n 0).F) :
    gammaW (data n 0).g (p s) 0 0 x = evF (p s 0) (Fin.tail x) := by
  have h : 0 < Fintype.card (data n 0).F - 1 := by
    rw [(data n 0).size]; exact (sample_bound n 0).1
  have hs : SieveCoeffs G (fun _ _ => 0) 0 v p := hc
  rw [gammaW_eq _ (data n 0).generator _ _ _ h h (hs.support s)]
  simp

def hamTest (G : SimpleGraph (Fin n)) (p : Coeff n v) :=
  tourTest G (fun _ _ => 0) 0 p 0

def Decision (T : Test) (P : ℝ) (sol : Prop) : Prop :=
  accept T P 3 ∈ Set.Icc (0 : ℝ) 1 ∧ (¬ sol → accept T P 3 = 0) ∧
  (sol → 2 / 3 ≤ accept T P 3)

theorem decision_of_promise {T : Test} {P : ℝ} {sol : Prop} (hp : 0 < P) (hu : P ≤ 1)
    (h : Promise T P sol) (hb : U01Y.BBHT T P) : Decision T P sol := by
  have hd := decide_test T P 3 sol hp hu hb h.1 h.2
  exact ⟨hd.1, hd.2.1, fun hy => le_trans (by norm_num : (2 : ℝ) / 3 ≤ 1 - (1 / 2) ^ 3)
    (hd.2.2 hy)⟩

variable {c : Parts}

/-- Undirected Hamiltonicity with balanced splits and three trials. -/
theorem C1 (a d : ℕ) (G : SimpleGraph (Fin n)) (p : Coeff n v)
    (hc : TourSieve G (fun _ _ => 0) 0 p) (h : Costs c (poly a d n))
    (hb : U01Y.BBHT (hamTest G p) (cycle n).P) :
    Decision (hamTest G p) (cycle n).P (∃ e, IsTour G e) ∧
    queries (cycle n).P 3 ≤ (hamCost (allowance c) n).queries ∧
    Fits (hamCost (allowance c) n) (poly a d n) 3 (cycle n).P
      (grid n * (cycleFactor n * newBase ^ n)) := by
  obtain ⟨hp, hu, _⟩ := cycle_bound n
  obtain ⟨hs, ha, hd⟩ := costs_spec h
  have ht := decision_of_promise hp hu (tour_promise hc 0 le_rfl) hb
  have he : below G (fun _ _ => 0) 0 ↔ ∃ e, IsTour G e := by simp [below, tourWt]
  rw [he] at ht
  exact ⟨ht, query_bound c _ _ hp hu, U01CM.C1 a d n hs ha hd⟩

def threshold (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ)
    (p : Coeff n v) (W : ℤ) :=
  if W < 0 then (0 : ℝ) else
    accept (tourTest G ℓ w p (min W.toNat w)) (cycle n).P (2 * numReps w)

/-- [3, Lemma 2] for each threshold in the binary search. -/
def ThresholdSearch (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ)
    (p : Coeff n v) : Prop :=
  ∀ W ≤ w, U01Y.BBHT (tourTest G ℓ w p W) (cycle n).P

def Optimum (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ) (w : ℕ) (q : ℤ → ℝ) : Prop :=
  ((¬ ∃ e, IsTour G e) → ∀ W, q W = 0) ∧
  ((∃ e, IsTour G e) → ∃ opt : ℕ,
    (∃ e, IsTour G e ∧ tourWt ℓ e = opt) ∧ (∀ e, IsTour G e → opt ≤ tourWt ℓ e) ∧
    OneSided q opt (1 / (3 * numTests w)) ∧
    searchE q (fun x => if (opt : ℤ) ≤ x then 1 else 0) (Nat.clog 2 (w + 1)) (-1) w = 1 ∧
    2 / 3 ≤ q w * searchE q (fun x => if x = (opt : ℤ) then 1 else 0)
      (Nat.clog 2 (w + 1)) (-1) w)

theorem optimum_of_tests {G : SimpleGraph (Fin n)} {ℓ : Fin n → Fin n → ℕ} {p : Coeff n v}
    (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) (hc : TourSieve G ℓ w p)
    (hb : ThresholdSearch G ℓ w p) : Optimum G ℓ w (threshold G ℓ w p) := by
  obtain ⟨hp, hu, _⟩ := cycle_bound n
  have ht (W : ℕ) (hW : W ≤ w) := decide_test (tourTest G ℓ w p W) (cycle n).P
    (2 * numReps w) (below G ℓ W) hp hu (hb W hW) (tour_promise hc W hW).1
    (tour_promise hc W hW).2
  constructor
  · intro hn W
    unfold threshold
    split
    · rfl
    · exact (ht (min W.toNat w) (min_le_right _ _)).2.1 (fun ⟨e, he, _⟩ => hn ⟨e, he⟩)
  · intro hy
    have hex : ∃ j, ∃ e, IsTour G e ∧ tourWt ℓ e = j := by
      obtain ⟨e, he⟩ := hy
      exact ⟨_, e, he, rfl⟩
    let opt := Nat.find hex
    have hmin (e) (he : IsTour G e) : opt ≤ tourWt ℓ e :=
      Nat.find_min' hex ⟨e, he, rfl⟩
    obtain ⟨e, he, hw⟩ := Nat.find_spec hex
    change tourWt ℓ e = opt at hw
    have how : opt ≤ w := hw ▸ hwt e he
    have hos : OneSided (threshold G ℓ w p) opt (1 / (3 * numTests w)) := by
      constructor
      · intro W
        unfold threshold
        split
        · norm_num
        · exact (ht (min W.toNat w) (min_le_right _ _)).1
      · intro W hW
        unfold threshold
        split
        · rfl
        · apply (ht (min W.toNat w) (min_le_right _ _)).2.1
          rintro ⟨e', he', hw'⟩
          have := hmin e' he'
          omega
      · intro W hW
        rw [threshold, if_neg (by omega)]
        exact (sub_le_sub_left (repetition_bound w).2 1).trans
          ((ht (min W.toNat w) (min_le_right _ _)).2.2 ⟨e, he, by omega⟩)
    refine ⟨opt, ⟨e, he, hw⟩, hmin, hos, searchE_ge hos _ _ _ (by exact_mod_cast how), ?_⟩
    exact (search_error_third (numTests w) (Nat.clog 2 (w + 1))
      (by unfold numTests; omega) (by unfold numTests; omega)).trans
      (search_success hos (by positivity) w _ (by positivity) (by exact_mod_cast how)
        (by exact_mod_cast Nat.le_pow_clog (by norm_num) (w + 1)))

/-- Minimum tour weight with one-sided threshold tests and no table of field values. -/
theorem C2 (a d : ℕ) (G : SimpleGraph (Fin n)) (ℓ : Fin n → Fin n → ℕ)
    (w : ℕ) (hwt : ∀ e, IsTour G e → tourWt ℓ e ≤ w) (p : Coeff n v)
    (hc : TourSieve G ℓ w p) (h : Costs c (poly a d (n + Nat.clog 2 (w + 1))))
    (hb : ThresholdSearch G ℓ w p) :
    Optimum G ℓ w (threshold G ℓ w p) ∧
    queries (cycle n).P (tspTrials w) ≤ (tsp (allowance c) n w).queries ∧
    ThresholdBudget w ∧ Fits (tsp (allowance c) n w) (poly a d (n + Nat.clog 2 (w + 1)))
      (tspTrials w) (cycle n).P (tspFactor n * U01C9.tspCost (max 1 (w : ℝ)) n) := by
  obtain ⟨hp, hu, _⟩ := cycle_bound n
  obtain ⟨hs, ha, hd⟩ := costs_spec h
  exact ⟨optimum_of_tests hwt hc hb, query_bound c _ _ hp hu, U01CM.C2 a d n w hs ha hd⟩

end
end U01Y
