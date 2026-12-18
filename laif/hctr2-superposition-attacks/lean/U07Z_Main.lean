import Mathlib
import HctrH

set_option exponentiation.threshold 1000

/-!
# Key recovery when every query uses its own tweak

Setting. The hash key is fixed, hence the hidden subgroup `S` is fixed. Query `i` is answered by
the cipher under tweak `T_i`; this is a permutation drawn from the model of the single-tweak
theorems, with its own randomness. The function attacked in query `i` is `g_i = Enc_{T_i} + id`.

Lean: cost model with named primitive costs. The primitives are
* `Q`: one query under one tweak, which yields exactly one sample of Simon's circuit for `g_i`;
  the cost of a run is the number of samples `n` drawn (stopping time `T`), and a run with budget
  `t` queries is cut at `t` samples;
* `F`: the failure probability of one tweak (probability that the good event `G_i` of the
  single-tweak theorem fails), bounded by `eps`;
* `U`: the union bound over the `t` tweaks, which costs the factor `t`.

Statements.
* `shift_every_tweak`: `S` does not depend on the tweak; the shift identity holds for every tweak
  with the same `S`.
* `sample_lemma4`: each sample lies in `S^perp`, and on `G_i` the probability of lying in a
  subspace `Y` of `S^perp` of dimension `j < d = dim S^perp` is at most `2^(j-d) + eps_i`.
* `union_bound`, `tweak_failure`: the probability that some good event fails is at most `t * eps`,
  with no independence between the tweaks.
* `SeqModel`, `seq_truncated_le`, `seq_expected_le`, `seq_output_eq`: the stopping time bound
  `E[T] <= sum_{i=1}^d 1/(1 - 2^-i - eps)` and the output `S` for independent samples with
  different laws; membership in `S^perp` is a hypothesis of the model and is not used to conclude
  spanning, the spanning probability comes from the bound on subspaces.
* `tweak_generic`, `tweak_hctr2`, `tweak_chctr_failure`, `tweak_pp_failure`: the assembled
  statements; `hctr2_numeric`, `chctr_numeric`, `pp_numeric_t`: the numeric bounds.
-/

open Finset SimonHCTR SimonHCTR.Simon HctrB
open Classical

namespace U07Z

noncomputable section

/-! ## The hidden subgroup does not depend on the tweak -/

section Indep
variable {K : Type*} [CommRing K] [CharP K 2] {l : ℕ} {ι : Type*}

/-- The subgroup `S_l` depends on the key only through the hash map `lam`. -/
theorem S2_eq_of_lam {k k' : HCTR2Key K l} (h : k.lam = k'.lam) : HctrE.S2 k = HctrE.S2 k' := by
  unfold HctrE.S2
  rw [h]

/-- With a fixed hash map, the subgroup is the same for all tweaks, and the shift identity
`Enc P = Enc (P + s) + s`, `Dec P = Dec (P + s) + s` holds for every tweak and every `s` in it. -/
theorem shift_every_tweak (k : ι → HCTR2Key K l) (h : ∀ i j, (k i).lam = (k j).lam) (i j : ι) :
    HctrE.S2 (k i) = HctrE.S2 (k j) ∧
      ∀ s ∈ HctrE.S2 (k j), ∀ P : K × (Fin l → K),
        HctrE.encP (k i) P = HctrE.encP (k i) (P + s) + s ∧
          HctrE.decP (k i) P = HctrE.decP (k i) (P + s) + s := by
  have hS : HctrE.S2 (k i) = HctrE.S2 (k j) := S2_eq_of_lam (h i j)
  refine ⟨hS, fun s hs P => HctrE.hctr2_forge (k i) ?_ P⟩
  rw [hS]
  exact hs

end Indep

/-! ## Probability bookkeeping: union bound and marginals -/

section Prob

/-- The union bound: no independence is needed. -/
theorem union_bound {Ω : Type*} [Fintype Ω] [DecidableEq Ω] (hΩ : 0 < Fintype.card Ω)
    {ι : Type*} [Fintype ι] (A : ι → Finset Ω) (ε : ℝ)
    (hA : ∀ i, ((A i).card : ℝ) / Fintype.card Ω ≤ ε) :
    ((univ.biUnion A).card : ℝ) / Fintype.card Ω ≤ Fintype.card ι * ε := by
  have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast hΩ
  rw [div_le_iff₀ hpos]
  have h1 : ((univ.biUnion A).card : ℝ) ≤ ∑ i, ((A i).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have h2 : ∀ i, ((A i).card : ℝ) ≤ ε * Fintype.card Ω := fun i => (div_le_iff₀ hpos).1 (hA i)
  calc ((univ.biUnion A).card : ℝ) ≤ ∑ i, ((A i).card : ℝ) := h1
    _ ≤ ∑ _i : ι, ε * Fintype.card Ω := Finset.sum_le_sum fun i _ => h2 i
    _ = Fintype.card ι * ε * Fintype.card Ω := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

/-- If the image of a uniform space under a map has the law of the uniform distribution on `P`
(`hm`), the event `A` that the image lies in `B` has the probability of `B`. -/
theorem frac_marginal {Ω P : Type*} [Fintype Ω] [Fintype P] (A : Finset Ω) (B : Finset P) (ε : ℝ)
    (hΩ : 0 < Fintype.card Ω) (hP : 0 < Fintype.card P)
    (hm : A.card * Fintype.card P = B.card * Fintype.card Ω)
    (hB : (B.card : ℝ) / Fintype.card P ≤ ε) : (A.card : ℝ) / Fintype.card Ω ≤ ε := by
  have hΩ' : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast hΩ.ne'
  have hP' : (Fintype.card P : ℝ) ≠ 0 := by exact_mod_cast hP.ne'
  have hm' : (A.card : ℝ) * Fintype.card P = B.card * Fintype.card Ω := by exact_mod_cast hm
  have e : (A.card : ℝ) / Fintype.card Ω = (B.card : ℝ) / Fintype.card P := by
    rw [div_eq_div_iff hΩ' hP']; exact hm'
  rw [e]; exact hB

/-- A counting bound `|B| * c ≤ |P|` gives the fraction `|B| / |P| ≤ 1 / c`. -/
theorem frac_of_nat {P : Type*} [Fintype P] (B : Finset P) (c : ℕ) (hc : 0 < c)
    (hP : 0 < Fintype.card P) (hB : B.card * c ≤ Fintype.card P) :
    (B.card : ℝ) / Fintype.card P ≤ 1 / (c : ℝ) := by
  have hP' : (0 : ℝ) < Fintype.card P := by exact_mod_cast hP
  have hc' : (0 : ℝ) < c := by exact_mod_cast hc
  rw [div_le_div_iff₀ hP' hc']
  have h : ((B.card * c : ℕ) : ℝ) ≤ (Fintype.card P : ℝ) := by exact_mod_cast hB
  push_cast at h
  linarith

/-- **Union bound over tweaks.** The query `m` uses the randomness `π ω m` in a finite set `P`,
uniformly distributed for each fixed `m < t` (`hunif`), with no assumption on the joint law. If
the bad set `B` has probability at most `ε`, then the probability that the randomness of some
query below `t` lies in `B` is at most `t * ε`. -/
theorem tweak_failure {Ω P : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] [Fintype P]
    [DecidableEq P] (t : ℕ) (π : Ω → ℕ → P) (B : Finset P) (ε : ℝ)
    (hunif : ∀ m, m < t → ∀ B' : Finset P,
      (univ.filter fun ω => π ω m ∈ B').card * Fintype.card P = B'.card * Fintype.card Ω)
    (hB : (B.card : ℝ) / Fintype.card P ≤ ε) :
    ((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈ B).card : ℝ) / Fintype.card Ω ≤ t * ε := by
  have hΩ : 0 < Fintype.card Ω := Fintype.card_pos
  have hP : 0 < Fintype.card P := by
    obtain ⟨ω⟩ := ‹Nonempty Ω›
    exact Fintype.card_pos_iff.2 ⟨π ω 0⟩
  have hU : (univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈ B) =
      univ.biUnion (fun i : Fin t => univ.filter fun ω => π ω i ∈ B) := by
    ext ω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    exact ⟨fun ⟨m, hm, h⟩ => ⟨⟨m, hm⟩, h⟩, fun ⟨i, h⟩ => ⟨i, i.2, h⟩⟩
  rw [hU]
  have := union_bound hΩ (fun i : Fin t => univ.filter fun ω => π ω i ∈ B) ε
    (fun i => frac_marginal _ B ε hΩ hP (hunif i i.2 B) hB)
  rw [Fintype.card_fin] at this
  exact this

end Prob

/-! ## Numeric bounds -/

section Numeric

/-- At most 516 tweaks, single-tweak failure `2^-460`: total failure below `2^-57`. -/
theorem hctr2_numeric (t : ℕ) (ht : t ≤ 516) : (t : ℝ) * (1 / 2 ^ 460) < 1 / 2 ^ 57 := by
  have h : (t : ℝ) ≤ 516 := by exact_mod_cast ht
  calc (t : ℝ) * (1 / 2 ^ 460) ≤ 516 * (1 / 2 ^ 460) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ < 1 / 2 ^ 57 := by norm_num

/-- At most 516 tweaks, single-tweak failure `2^-127`: total failure below `2^-57`. -/
theorem chctr_numeric (t : ℕ) (ht : t ≤ 516) : (t : ℝ) * (1 / 2 ^ 127) < 1 / 2 ^ 57 := by
  have h : (t : ℝ) ≤ 516 := by exact_mod_cast ht
  calc (t : ℝ) * (1 / 2 ^ 127) ≤ 516 * (1 / 2 ^ 127) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ < 1 / 2 ^ 57 := by norm_num

/-- At most 516 tweaks, single-tweak failure `4 / 2^64 + 1 / 2^900`: total below `2^-51`. -/
theorem pp_numeric_t (t : ℕ) (ht : t ≤ 516) :
    (t : ℝ) * ((4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900) < 1 / 2 ^ 51 := by
  have h : (t : ℝ) ≤ 516 := by exact_mod_cast ht
  calc (t : ℝ) * ((4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900) ≤ 516 * ((4 : ℝ) / 2 ^ 64 + 1 / 2 ^ 900) :=
        mul_le_mul_of_nonneg_right h (by positivity)
    _ < 1 / 2 ^ 51 := HctrE.pp_numeric_516

end Numeric

/-! ## Samples with different laws -/

section Generic
variable {D : ℕ}

/-- **Lemma 4 for tweak dependent functions.** For every query `i`, each sample lies in `S^perp`
(the shift identity holds for every tweak), and on the good event `G i` of the tweak the sample
lies in a subspace `Y` of `S^perp` of dimension `j < d = dim S^perp` with probability at most
`2^(j-d) + eps_i`. -/
theorem sample_lemma4 {ι : Type*} {β : Type*} [Fintype β] [DecidableEq β] (g : ι → Vec D → β)
    (S : Submodule (ZMod 2) (Vec D)) (ε : ι → ℝ) (G : ι → Prop)
    (hinv : ∀ i, ∀ s ∈ S, ∀ x, g i (x + s) = g i x) (hε0 : ∀ i, 0 ≤ ε i)
    (hcoll : ∀ i, G i → ∀ u, u ∉ S → pcoll (g i) u ≤ ε i) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) (i : ι) :
    (∀ y, y ∉ perpSub S → simonProb (g i) y = 0) ∧
    (G i → ∀ Y : Submodule (ZMod 2) (Vec D), Y ≤ perpSub S → ∀ j : ℕ,
      Module.finrank (ZMod 2) Y = j → j < d →
      ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb (g i) y ≤ (2 : ℝ) ^ ((j : ℤ) - d) + ε i) :=
  ⟨fun y hy => HctrB.lemma4_support (g i) S (hinv i) y hy,
   fun hG Y hY j hj hjd =>
    HctrB.lemma4 (g i) S Y (ε i) (hε0 i) (hinv i) (hcoll i hG) d j hd hY hj hjd⟩

/-- The probability that the first `n` samples, drawn independently with the laws `P 0, P 1, ...`,
do not yet span a space of dimension `d`, starting from the span `V`. -/
def tailSeq (P : ℕ → Vec D → ℝ) (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) (n : ℕ) : ℝ :=
  ∑ w : Fin n → Vec D, (∏ i : Fin n, P (i : ℕ) (w i)) *
    HctrB.ind d (V ⊔ Submodule.span (ZMod 2) (Set.range w))

/-- `Pr[T > n]` for the stopping time `T` of the first `n` with span of dimension `d`. -/
def tailProbSeq (P : ℕ → Vec D → ℝ) (d : ℕ) (n : ℕ) : ℝ := tailSeq P d ⊥ n

theorem tailSeq_nonneg {P : ℕ → Vec D → ℝ} (hP : ∀ m y, 0 ≤ P m y) (d : ℕ)
    (V : Submodule (ZMod 2) (Vec D)) (n : ℕ) : 0 ≤ tailSeq P d V n :=
  Finset.sum_nonneg fun _ _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => hP _ _) (HctrB.ind_nonneg _ _)

theorem tailSeq_zero (P : ℕ → Vec D → ℝ) (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) :
    tailSeq P d V 0 = HctrB.ind d V := by
  unfold tailSeq
  rw [Fintype.sum_unique]
  have h : V ⊔ Submodule.span (ZMod 2) (Set.range (default : Fin 0 → Vec D)) = V := by
    simp [Set.range_eq_empty]
  simp

/-- One step: condition on the first sample, which has the law `P 0`; the others follow the
shifted sequence of laws. -/
theorem tailSeq_succ (P : ℕ → Vec D → ℝ) (d : ℕ) (V : Submodule (ZMod 2) (Vec D)) (n : ℕ) :
    tailSeq P d V (n + 1) =
      ∑ y : Vec D, P 0 y * tailSeq (fun i => P (i + 1)) d (V ⊔ Submodule.span (ZMod 2) {y}) n := by
  unfold tailSeq
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Vec D)).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun w _ => ?_)
  have hr : Set.range (Fin.cons y w : Fin (n + 1) → Vec D) = insert y (Set.range w) :=
    Fin.range_cons y w
  have hs : V ⊔ Submodule.span (ZMod 2)
        (Set.range ((Fin.consEquiv fun _ : Fin (n + 1) => Vec D) (y, w)))
      = V ⊔ Submodule.span (ZMod 2) {y} ⊔ Submodule.span (ZMod 2) (Set.range w) := by
    rw [Fin.consEquiv_apply, hr, Submodule.span_insert, ← sup_assoc]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Fin.val_zero, Fin.val_succ]
  rw [Fin.consEquiv_apply] at hs
  rw [HctrB.ind_congr d hs]
  ring

/-- The model of independent samples with different laws. The law `P m` of sample `m` is a
probability distribution on bit vectors supported on `S^perp` (this holds for every tweak), and for
the first `t` samples it satisfies the subspace bound of Lemma 4: a subspace `V` of `S^perp` of
dimension `j < d` has probability at most `2^(j-d) + eps`. -/
structure SeqModel (S : Submodule (ZMod 2) (Vec D)) (d : ℕ) (ε : ℝ) (t : ℕ)
    (P : ℕ → Vec D → ℝ) : Prop where
  nonneg : ∀ m y, 0 ≤ P m y
  sum_one : ∀ m, ∑ y, P m y = 1
  supp : ∀ m y, P m y ≠ 0 → y ∈ perpSub S
  prog : ∀ m, m < t → ∀ V : Submodule (ZMod 2) (Vec D), V ≤ perpSub S →
    Module.finrank (ZMod 2) V < d →
    ∑ y ∈ univ.filter (fun y => y ∈ V), P m y ≤
      (2 : ℝ) ^ (((Module.finrank (ZMod 2) V : ℕ) : ℤ) - d) + ε

theorem SeqModel.shift {S : Submodule (ZMod 2) (Vec D)} {d : ℕ} {ε : ℝ} {t : ℕ}
    {P : ℕ → Vec D → ℝ} (h : SeqModel S d ε (t + 1) P) :
    SeqModel S d ε t (fun i => P (i + 1)) :=
  ⟨fun m y => h.nonneg (m + 1) y, fun m => h.sum_one (m + 1), fun m y => h.supp (m + 1) y,
    fun m hm V hV hlt => h.prog (m + 1) (by omega) V hV hlt⟩

/-- The key induction: from a current span `V` inside `S^perp`, the expected number of further
samples among the first `N ≤ t` is at most `Σ_{i=1}^{d - dim V} 1/(1 - 2^{-i} - ε)`. -/
theorem seq_partial_sum_le {S : Submodule (ZMod 2) (Vec D)} (ε : ℝ) (h1 : ε ≤ 1 / 8) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) (N : ℕ) :
    ∀ (t : ℕ) (P : ℕ → Vec D → ℝ), SeqModel S d ε t P → N ≤ t →
      ∀ V : Submodule (ZMod 2) (Vec D), V ≤ perpSub S →
        ∑ n ∈ range N, tailSeq P d V n ≤ Gsum ε (d - Module.finrank (ZMod 2) V) := by
  induction N with
  | zero =>
    intro t P _ _ V _
    simpa using Gsum_nonneg ε h1 _
  | succ N ih =>
    intro t P hP hN V hV
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    have hP' := hP.shift
    have hjd : Module.finrank (ZMod 2) V ≤ d := hd ▸ finrank_le_of_le S V hV
    rcases Nat.lt_or_ge (Module.finrank (ZMod 2) V) d with hlt | hge
    · obtain ⟨m, hm⟩ : ∃ m, d - Module.finrank (ZMod 2) V = m + 1 :=
        ⟨d - Module.finrank (ZMod 2) V - 1, by omega⟩
      rw [hm]
      rw [Finset.sum_range_succ', tailSeq_zero, HctrB.ind_of_lt hlt]
      simp only [tailSeq_succ]
      rw [Finset.sum_comm]
      have hstep : ∀ y : Vec D, ∑ n ∈ range N, P 0 y *
          tailSeq (fun i => P (i + 1)) d (V ⊔ Submodule.span (ZMod 2) {y}) n ≤
          P 0 y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m) := by
        intro y
        rw [← Finset.mul_sum]
        by_cases hy0 : P 0 y = 0
        · simp [hy0]
        · apply mul_le_mul_of_nonneg_left _ (hP.nonneg 0 y)
          have hyS := hP.supp 0 y hy0
          have hle : V ⊔ Submodule.span (ZMod 2) {y} ≤ perpSub S :=
            sup_le hV ((Submodule.span_singleton_le_iff_mem y _).2 hyS)
          by_cases hyV : y ∈ V
          · rw [if_pos hyV]
            have : V ⊔ Submodule.span (ZMod 2) {y} = V :=
              sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem y V).2 hyV)
            rw [this]
            have := ih t' (fun i => P (i + 1)) hP' (by omega) V hV
            rwa [hm] at this
          · rw [if_neg hyV]
            have h := ih t' (fun i => P (i + 1)) hP' (by omega) _ hle
            have hr : Module.finrank (ZMod 2) ↥(V ⊔ Submodule.span (ZMod 2) {y}) =
                Module.finrank (ZMod 2) V + 1 := Submodule.finrank_sup_span_singleton hyV
            rw [hr] at h
            have : d - (Module.finrank (ZMod 2) V + 1) = m := by omega
            rwa [this] at h
      calc (∑ y : Vec D, ∑ n ∈ range N, P 0 y *
              tailSeq (fun i => P (i + 1)) d (V ⊔ Submodule.span (ZMod 2) {y}) n) + 1
          ≤ (∑ y : Vec D, P 0 y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)) + 1 := by
            have := Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset (Vec D))) => hstep y)
            linarith
        _ ≤ Gsum ε (m + 1) := by
            set pV : ℝ := ∑ y ∈ univ.filter (fun y => y ∈ V), P 0 y with hpV
            have hsplit : ∑ y : Vec D, P 0 y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)
                = pV * Gsum ε (m + 1) + (1 - pV) * Gsum ε m := by
              have hs := hP.sum_one 0
              rw [← Finset.sum_filter_add_sum_filter_not univ (fun y => y ∈ V)] at hs ⊢
              have e1 : ∑ y ∈ univ.filter (fun y => y ∈ V),
                    P 0 y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)
                  = pV * Gsum ε (m + 1) := by
                rw [hpV, Finset.sum_mul]
                refine Finset.sum_congr rfl (fun y hy => ?_)
                rw [if_pos (Finset.mem_filter.1 hy).2]
              have e2 : ∑ y ∈ univ.filter (fun y => ¬ y ∈ V),
                    P 0 y * (if y ∈ V then Gsum ε (m + 1) else Gsum ε m)
                  = (∑ y ∈ univ.filter (fun y => ¬ y ∈ V), P 0 y) * Gsum ε m := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl (fun y hy => ?_)
                rw [if_neg (Finset.mem_filter.1 hy).2]
              rw [e1, e2]
              congr 2
              linarith
            have hpb : pV ≤ 1 / (2 : ℝ) ^ (m + 1) + ε := by
              have := hP.prog 0 (by omega) V hV hlt
              have e : (2 : ℝ) ^ (((Module.finrank (ZMod 2) V : ℕ) : ℤ) - d) =
                  1 / 2 ^ (m + 1) := by
                have : (((Module.finrank (ZMod 2) V : ℕ) : ℤ) - d) = -((m + 1 : ℕ) : ℤ) := by
                  omega
                rw [this, _root_.zpow_neg, zpow_natCast, one_div]
              rw [e] at this
              exact this
            rw [hsplit]
            have := stage_arith ε pV h1 m hpb
            linarith
    · have heq : Module.finrank (ZMod 2) V = d := le_antisymm hjd hge
      have hz : ∀ n, tailSeq P d V n = 0 := by
        intro n
        unfold tailSeq
        refine Finset.sum_eq_zero (fun w _ => ?_)
        have : d ≤ Module.finrank (ZMod 2) ↥(V ⊔ Submodule.span (ZMod 2) (Set.range w)) := by
          rw [← heq]; exact Submodule.finrank_mono le_sup_left
        rw [HctrB.ind_of_ge this, mul_zero]
      simp only [hz, Finset.sum_const_zero]
      exact Gsum_nonneg ε h1 _

/-- Truncated expectation `E[min(T, t)] = Σ_{n < t} Pr[T > n] ≤ Σ_{i=1}^{d} 1/(1 - 2^{-i} - ε)`. -/
theorem seq_truncated_le {S : Submodule (ZMod 2) (Vec D)} {d : ℕ} {ε : ℝ} {t : ℕ}
    {P : ℕ → Vec D → ℝ} (h1 : ε ≤ 1 / 8) (hd : Module.finrank (ZMod 2) (perpSub S) = d)
    (hP : SeqModel S d ε t P) :
    ∑ n ∈ range t, tailProbSeq P d n ≤ ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) := by
  have h := seq_partial_sum_le ε h1 d hd t t P hP le_rfl ⊥ bot_le
  have e : Module.finrank (ZMod 2) (⊥ : Submodule (ZMod 2) (Vec D)) = 0 := by simp
  rw [e, Nat.sub_zero] at h
  exact h

/-- If the model holds for every horizon, `E[T]` is finite and at most
`Σ_{i=1}^{d} 1/(1 - 2^{-i} - ε)`. -/
theorem seq_expected_le {S : Submodule (ZMod 2) (Vec D)} {d : ℕ} {ε : ℝ}
    {P : ℕ → Vec D → ℝ} (h1 : ε ≤ 1 / 8) (hd : Module.finrank (ZMod 2) (perpSub S) = d)
    (hall : ∀ t, SeqModel S d ε t P) :
    Summable (tailProbSeq P d) ∧
      ∑' n, tailProbSeq P d n ≤ ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) := by
  have hb : ∀ N, ∑ n ∈ range N, tailProbSeq P d n ≤ ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) :=
    fun N => seq_truncated_le h1 hd (hall N)
  have hnn : ∀ n, 0 ≤ tailProbSeq P d n := fun n => tailSeq_nonneg (hall 0).nonneg d ⊥ n
  exact ⟨summable_of_sum_range_le hnn hb, Real.tsum_le_of_sum_range_le hnn hb⟩

/-- The output is exactly `S`: samples in the support of their laws that span a space of
dimension `d = dim S^perp` have orthogonal complement `S`. -/
theorem seq_output_eq {S : Submodule (ZMod 2) (Vec D)} {d : ℕ} {ε : ℝ} {t : ℕ}
    {P : ℕ → Vec D → ℝ} (hd : Module.finrank (ZMod 2) (perpSub S) = d)
    (hP : SeqModel S d ε t P) {n : ℕ} (w : Fin n → Vec D) (hw : ∀ i : Fin n, P (i : ℕ) (w i) ≠ 0)
    (hdim : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) = d) (u : Vec D) :
    u ∈ perp (Submodule.span (ZMod 2) (Set.range w)) ↔ u ∈ S := by
  have hle : Submodule.span (ZMod 2) (Set.range w) ≤ perpSub S := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact hP.supp (i : ℕ) (w i) (hw i)
  have heq : Submodule.span (ZMod 2) (Set.range w) = perpSub S :=
    Submodule.eq_of_le_of_finrank_eq hle (hdim.trans hd.symm)
  rw [heq]
  exact perp_perpSub S u

/-- The laws of the Simon samples of tweak dependent functions `g m` form a `SeqModel`, given the
shift invariance for every tweak and the collision bound for the first `t` tweaks. -/
theorem seqModel_simon {β : Type*} [Fintype β] [DecidableEq β] (g : ℕ → Vec D → β)
    (S : Submodule (ZMod 2) (Vec D)) (hinv : ∀ m, ∀ s ∈ S, ∀ x, g m (x + s) = g m x)
    (ε : ℝ) (hε0 : 0 ≤ ε) (t : ℕ)
    (hcoll : ∀ m, m < t → ∀ u, u ∉ S → pcoll (g m) u ≤ ε) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d) :
    SeqModel S d ε t (fun m => simonProb (g m)) :=
  ⟨fun m y => HctrB.simonProb_nonneg (g m) y, fun m => HctrB.sum_simonProb_one (g m),
   fun m y hy => HctrB.mem_perpSub_of_ne_zero (g m) S (hinv m) y hy,
   fun m hm V _ _ => HctrB.lemma4_general (g m) S V ε hε0 (hcoll m hm) d _ hd rfl⟩

/-- **Lemma 4 and Theorem 5 for samples with a different tweak each.** The functions `g m` are
`S`-invariant for every tweak and have collision probabilities at most `ε ≤ 1/8` outside `S` for
the first `t` tweaks. Then (a) each sample lies in a proper subspace `Y` of `S^perp` of dimension
`j` with probability at most `2^(j-d) + ε`; (b) samples in the support spanning dimension
`d = dim S^perp` have orthogonal complement `S`; (c) the expected number of samples among the
first `t`, `E[min(T, t)]`, is at most `Σ_{i=1}^d 1/(1 - 2^-i - ε)`, which is at most
`d + 1.61 + 6 d ε`. -/
theorem tweak_generic {β : Type*} [Fintype β] [DecidableEq β] (g : ℕ → Vec D → β)
    (S : Submodule (ZMod 2) (Vec D)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (t d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d)
    (hinv : ∀ m, ∀ s ∈ S, ∀ x, g m (x + s) = g m x)
    (hcoll : ∀ m, m < t → ∀ u, u ∉ S → pcoll (g m) u ≤ ε) :
    (∀ m, m < t → ∀ Y : Submodule (ZMod 2) (Vec D), Y ≤ perpSub S → ∀ j : ℕ,
      Module.finrank (ZMod 2) Y = j → j < d →
      ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb (g m) y ≤ (2 : ℝ) ^ ((j : ℤ) - d) + ε) ∧
    (∀ (n : ℕ) (w : Fin n → Vec D), (∀ i : Fin n, simonProb (g (i : ℕ)) (w i) ≠ 0) →
      Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) = d →
      ∀ u, u ∈ perp (Submodule.span (ZMod 2) (Set.range w)) ↔ u ∈ S) ∧
    ∑ n ∈ range t, tailProbSeq (fun m => simonProb (g m)) d n ≤
      ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) ∧
    ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) ≤ (d : ℝ) + 161 / 100 + 6 * (d : ℝ) * ε := by
  have hP := seqModel_simon g S hinv ε hε0 t hcoll d hd
  refine ⟨?_, ?_, seq_truncated_le hε1 hd hP, lasVegas_sum_le d ε hε0 hε1⟩
  · intro m hm Y hY j hj hjd
    exact HctrB.lemma4 (g m) S Y ε hε0 (hinv m) (hcoll m hm) d j hd hY hj hjd
  · intro n w hw hdim u
    exact seq_output_eq hd hP w hw hdim u

/-- The same with every query allowed: `E[T]` is finite and bounded. -/
theorem tweak_generic_all {β : Type*} [Fintype β] [DecidableEq β] (g : ℕ → Vec D → β)
    (S : Submodule (ZMod 2) (Vec D)) (ε : ℝ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 8) (d : ℕ)
    (hd : Module.finrank (ZMod 2) (perpSub S) = d)
    (hinv : ∀ m, ∀ s ∈ S, ∀ x, g m (x + s) = g m x)
    (hcoll : ∀ m, ∀ u, u ∉ S → pcoll (g m) u ≤ ε) :
    Summable (tailProbSeq (fun m => simonProb (g m)) d) ∧
      ∑' n, tailProbSeq (fun m => simonProb (g m)) d n ≤
        ∑ i ∈ Icc 1 d, 1 / (1 - 1 / (2 : ℝ) ^ i - ε) :=
  seq_expected_le hε1 hd (fun t => seqModel_simon g S hinv ε hε0 t (fun m _ => hcoll m) d hd)

/-- Non-vacuity of `tweak_generic`. (1) For `D = 1`, `g m = id` for every tweak, `S = ⊥`,
`ε = 0`, `t = 2`, `d = 1`, all hypotheses hold. (2) Without the collision hypothesis the
conclusion fails: for the constant function the sample is `0` with probability one, so the subspace
bound `2^(0-1) + 1/8` fails for `Y = ⊥`. -/
theorem tweak_generic_content :
    (∃ (g : ℕ → Vec 1 → Vec 1) (S : Submodule (ZMod 2) (Vec 1)) (ε : ℝ) (t d : ℕ),
      0 ≤ ε ∧ ε ≤ 1 / 8 ∧ Module.finrank (ZMod 2) (perpSub S) = d ∧ 0 < d ∧
      (∀ m, ∀ s ∈ S, ∀ x, g m (x + s) = g m x) ∧
      (∀ m, m < t → ∀ u, u ∉ S → pcoll (g m) u ≤ ε)) ∧
    (∃ (g : ℕ → Vec 1 → Unit) (S : Submodule (ZMod 2) (Vec 1)) (t d : ℕ),
      (∀ m, ∀ s ∈ S, ∀ x, g m (x + s) = g m x) ∧ Module.finrank (ZMod 2) (perpSub S) = d ∧
      0 < d ∧
      ¬ (∀ m, m < t → ∀ Y : Submodule (ZMod 2) (Vec 1), Y ≤ perpSub S → ∀ j : ℕ,
        Module.finrank (ZMod 2) Y = j → j < d →
        ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb (g m) y ≤
          (2 : ℝ) ^ ((j : ℤ) - d) + 1 / 8)) := by
  constructor
  · refine ⟨fun _ => id, ⊥, 0, 2, 1, le_rfl, by norm_num, HctrB.finrank_perpSub_bot_one,
      by norm_num, ?_, ?_⟩
    · intro m s hs x
      rw [Submodule.mem_bot] at hs
      subst hs
      simp
    · intro m _ u hu
      rw [HctrB.id_pcoll u (by simpa using hu)]
  · refine ⟨fun _ _ => (), ⊥, 1, 1, ?_, HctrB.finrank_perpSub_bot_one, by norm_num, ?_⟩
    · intro m s _ x; rfl
    · intro h
      have h0 := h 0 (by norm_num) ⊥ bot_le 0 (by simp) (by norm_num)
      have hfilt : (univ.filter (fun y => y ∈ (⊥ : Submodule (ZMod 2) (Vec 1)))) = {0} := by
        ext y; simp
      rw [hfilt, Finset.sum_singleton, HctrB.simonProb_const, if_pos rfl] at h0
      norm_num at h0

end Generic

/-! ## Transfer from bit vectors to the cipher -/

section Bits

theorem bit_inv {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] {D : ℕ} {β : Type*} (e : X ≃+ Vec D) (g : X → β)
    (S : AddSubgroup X) (hinv : ∀ s ∈ S, ∀ x, g (x + s) = g x) :
    ∀ s ∈ HctrE.bitSub e S, ∀ x, HctrE.bitFn e g (x + s) = HctrE.bitFn e g x := by
  intro s hs x
  have hs' := (HctrE.mem_bitSub e S s).1 hs
  have := hinv _ hs' (e.symm x)
  simpa [HctrE.bitFn, map_add] using this

theorem bit_coll {X : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] {D : ℕ} {β : Type*}
    [Fintype β] [DecidableEq β] (e : X ≃+ Vec D) (g : X → β) (S : AddSubgroup X) (ε : ℝ)
    (hε : ∀ t, t ∉ S → HctrC.collProb g t ≤ ε) :
    ∀ t, t ∉ HctrE.bitSub e S → pcoll (HctrE.bitFn e g) t ≤ ε := by
  intro t ht
  have ht' : e.symm t ∉ S := fun h => ht ((HctrE.mem_bitSub e S t).2 h)
  have := hε _ ht'
  rw [← HctrE.pcoll_bitFn e g] at this
  simpa using this

end Bits

/-! ## HCTR2, CHCTR and HCTR++ with a different tweak for every query -/

section Ciphers
variable {K : Type*} [Field K] [CharP K 2] [Fintype K] [DecidableEq K]

/-- The collision bound of one tweak, on the good event `Δ(π) < 2n`. -/
theorem hctr2_coll (hcard : Fintype.card K = 2 ^ 128) (π : Equiv.Perm K) (k : HCTR2Key K 1)
    (hπ : ⇑π = k.E) (hX : Function.Injective (fun S => k.X S 0))
    (hΔ : HctrC.deltaMax π < 2 * 128) :
    ∀ u, u ∉ HctrE.S2 k → HctrC.collProb (HctrC.gp k) u ≤ (256 : ℝ) / 2 ^ 128 := by
  rintro ⟨a, δ⟩ ht
  have hu : a + k.lam δ ≠ 0 := by
    intro h
    apply ht
    rw [HctrE.mem_S2]
    exact ⟨δ, by rw [CharTwo.add_eq_zero] at h; rw [h]⟩
  have h1 := HctrC.prop7_prob k hX a δ hu
  have h2 : (HctrC.deltaMax k.E : ℝ) ≤ 256 := by
    rw [← hπ]; exact_mod_cast hΔ.le
  have hc : (Fintype.card K : ℝ) = 2 ^ 128 := by exact_mod_cast hcard
  rw [hc] at h1
  refine h1.trans ?_
  gcongr

/-- **Failure probability, HCTR2.** For each query below `t` the permutation `π ω m` is uniform
on the permutations of `K` (no assumption on the joint law). The probability that some query has
a permutation with `Δ ≥ 2n` is at most `t * 2^-460`. -/
theorem tweak_hctr2_failure (hcard : Fintype.card K = 2 ^ 128) (t : ℕ)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (π : Ω → ℕ → Equiv.Perm K)
    (hunif : ∀ m, m < t → ∀ B : Finset (Equiv.Perm K),
      (univ.filter fun ω => π ω m ∈ B).card * Fintype.card (Equiv.Perm K) =
        B.card * Fintype.card Ω) :
    ((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈
        (univ.filter fun p : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax p)).card : ℝ) /
        Fintype.card Ω ≤ t * (1 / 2 ^ 460) := by
  have h := (HctrE.thm1_hctr2 (K := K) hcard).1
  have hB := frac_of_nat _ (2 ^ 460) (by positivity) Fintype.card_pos h.le
  rw [Nat.cast_pow, Nat.cast_ofNat] at hB
  exact tweak_failure t π _ _ hunif hB

/-- Total failure of the HCTR2 attack with at most 516 tweaks is below `2^-57`. -/
theorem tweak_hctr2_failure_lt (hcard : Fintype.card K = 2 ^ 128) (t : ℕ) (ht : t ≤ 516)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (π : Ω → ℕ → Equiv.Perm K)
    (hunif : ∀ m, m < t → ∀ B : Finset (Equiv.Perm K),
      (univ.filter fun ω => π ω m ∈ B).card * Fintype.card (Equiv.Perm K) =
        B.card * Fintype.card Ω) :
    ((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈
        (univ.filter fun p : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax p)).card : ℝ) /
        Fintype.card Ω < 1 / 2 ^ 57 :=
  (tweak_hctr2_failure hcard t π hunif).trans_lt (hctr2_numeric t ht)

/-- **HCTR2 with a different tweak for every query, hash key fixed.** The key `w` is fixed, query
`m` is answered under the permutation `π ω m` with key `k ω m` (hash map `lamPoly 1 w` for every
tweak). Then (1) the hidden subgroup is the same for all tweaks; (2) the probability that some
good event `Δ(π ω m) < 2n` fails, `m < t`, is at most `t * 2^-460`; (3) if all good events hold,
then for every bit identification `e`, each sample lies in a subspace `Y` of `S^perp` of
dimension `j < 128` with probability at most `2^(j-128) + 256/2^128`; samples in the support
spanning dimension `128` have orthogonal complement exactly `S`; and the expected number of
samples among the first `t` is at most `130`. -/
theorem tweak_hctr2 (hcard : Fintype.card K = 2 ^ 128) (w : K) (t : ℕ)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (π : Ω → ℕ → Equiv.Perm K)
    (hunif : ∀ m, m < t → ∀ B : Finset (Equiv.Perm K),
      (univ.filter fun ω => π ω m ∈ B).card * Fintype.card (Equiv.Perm K) =
        B.card * Fintype.card Ω)
    (k : Ω → ℕ → HCTR2Key K 1) (hk : ∀ ω m, ⇑(π ω m) = (k ω m).E)
    (hlam : ∀ ω m, (k ω m).lam = lamPoly 1 w)
    (hX : ∀ ω m, Function.Injective (fun S => (k ω m).X S 0)) :
    (∀ ω m m', HctrE.S2 (k ω m) = HctrE.S2 (k ω m')) ∧
    (((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈
        (univ.filter fun p : Equiv.Perm K => 2 * 128 ≤ HctrC.deltaMax p)).card : ℝ) /
        Fintype.card Ω ≤ t * (1 / 2 ^ 460)) ∧
    ∀ ω, (∀ m, m < t → HctrC.deltaMax (π ω m) < 2 * 128) →
      ∀ e : (K × (Fin 1 → K)) ≃+ Vec 256,
        (∀ m, m < t → ∀ Y : Submodule (ZMod 2) (Vec 256),
          Y ≤ perpSub (HctrE.bitSub e (HctrE.S2 (k ω 0))) → ∀ j : ℕ,
          Module.finrank (ZMod 2) Y = j → j < 128 →
          ∑ y ∈ univ.filter (fun y => y ∈ Y), simonProb (HctrE.bitFn e (HctrC.gp (k ω m))) y ≤
            (2 : ℝ) ^ ((j : ℤ) - (128 : ℕ)) + 256 / 2 ^ 128) ∧
        (∀ (n : ℕ) (v : Fin n → Vec 256),
          (∀ i : Fin n, simonProb (HctrE.bitFn e (HctrC.gp (k ω (i : ℕ)))) (v i) ≠ 0) →
          Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) = 128 →
          ∀ u, u ∈ perp (Submodule.span (ZMod 2) (Set.range v)) ↔
            e.symm u ∈ HctrE.S2 (k ω 0)) ∧
        ∑ n ∈ range t, tailProbSeq
          (fun m => simonProb (HctrE.bitFn e (HctrC.gp (k ω m)))) 128 n ≤ 130 := by
  have hS2 : ∀ ω m m', HctrE.S2 (k ω m) = HctrE.S2 (k ω m') := fun ω m m' =>
    S2_eq_of_lam (by rw [hlam, hlam])
  refine ⟨hS2, tweak_hctr2_failure hcard t π hunif, ?_⟩
  intro ω hgood e
  have hSm : ∀ m, HctrE.S2 (k ω m) = HctrE.S2 (k ω 0) := fun m => hS2 ω m 0
  have hS : Nat.card (HctrE.S2 (k ω 0)) = 2 ^ 128 := by
    rw [HctrE.card_S2, hcard, pow_one]
  have hd : Module.finrank (ZMod 2)
      (perpSub (HctrE.bitSub e (HctrE.S2 (k ω 0)))) = 128 :=
    (HctrE.finrank_perp_bitSub e _ 128 hS).trans (by norm_num)
  have hinv : ∀ m, ∀ s ∈ HctrE.bitSub e (HctrE.S2 (k ω 0)), ∀ x,
      HctrE.bitFn e (HctrC.gp (k ω m)) (x + s) = HctrE.bitFn e (HctrC.gp (k ω m)) x := by
    intro m
    exact bit_inv e _ _ (fun s hs x =>
      HctrE.gp_invariant (k ω m) s (by rw [hSm m]; exact hs) x)
  have hcoll : ∀ m, m < t → ∀ u, u ∉ HctrE.bitSub e (HctrE.S2 (k ω 0)) →
      pcoll (HctrE.bitFn e (HctrC.gp (k ω m))) u ≤ (256 : ℝ) / 2 ^ 128 := by
    intro m hm
    refine bit_coll e _ _ _ (fun u hu => ?_)
    rw [← hSm m] at hu
    exact hctr2_coll hcard (π ω m) (k ω m) (hk ω m) (hX ω m) (hgood m hm) u hu
  obtain ⟨h1, h2, h3, h4⟩ := tweak_generic (fun m => HctrE.bitFn e (HctrC.gp (k ω m)))
    (HctrE.bitSub e (HctrE.S2 (k ω 0))) (256 / 2 ^ 128) (by positivity) (by norm_num) t 128 hd
    hinv hcoll
  refine ⟨h1, fun n v hv hdim u => ?_, ?_⟩
  · rw [h2 n v hv hdim u]
    exact HctrE.mem_bitSub e _ u
  · refine h3.trans (h4.trans ?_)
    norm_num

/-- **Failure probability, CHCTR.** For each query below `t` the pair of permutations is uniform;
the probability that some query has a pair in the bad set of the single-tweak theorem is below
`2^-57` for at most 516 tweaks. -/
theorem tweak_chctr_failure (hcard : Fintype.card K = 2 ^ 128) {f : K → K}
    (hf : Function.Injective f) (t : ℕ) (ht : t ≤ 516)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (π : Ω → ℕ → Equiv.Perm K × Equiv.Perm K)
    (hunif : ∀ m, m < t → ∀ B : Finset (Equiv.Perm K × Equiv.Perm K),
      (univ.filter fun ω => π ω m ∈ B).card * Fintype.card (Equiv.Perm K × Equiv.Perm K) =
        B.card * Fintype.card Ω) :
    ((univ.filter fun ω => ∃ m, m < t ∧ π ω m ∈ HctrC.badC (HctrG.WConc f)).card : ℝ) /
        Fintype.card Ω < 1 / 2 ^ 57 := by
  have h := (HctrG.thm1_chctr_concrete hcard hf).1
  have hB := frac_of_nat _ (2 ^ 127) (by positivity) Fintype.card_pos h.le
  rw [Nat.cast_pow, Nat.cast_ofNat] at hB
  exact (tweak_failure t π _ _ hunif hB).trans_lt (chctr_numeric t ht)

end Ciphers

section PP
variable {K F : Type} [CommRing K] [CharP K 2] [Fintype K] [DecidableEq K] [Field F] [CharP F 2]

/-- **Failure probability, HCTR++.** For each query below `t` the key randomness is uniform; the
probability that some query has `eps > 2 / 2^64` is below `2^-51` for at most 516 tweaks. -/
theorem tweak_pp_failure (ι : F ≃+ K × K) (M : HctrF.Model K F) (hM : M.Good)
    (hcard : Fintype.card K = 2 ^ 128) (t : ℕ) (ht : t ≤ 516)
    {Ω : Type*} [Fintype Ω] [DecidableEq Ω] [Nonempty Ω] (ω' : Ω → ℕ → HctrF.Omega K)
    (hunif : ∀ m, m < t → ∀ B : Finset (HctrF.Omega K),
      (univ.filter fun ω => ω' ω m ∈ B).card * Fintype.card (HctrF.Omega K) =
        B.card * Fintype.card Ω) :
    ((univ.filter fun ω => ∃ m, m < t ∧ ω' ω m ∈
        (univ.filter fun x : HctrF.Omega K => 2 / (2 : ℝ) ^ 64 < HctrF.epsF ι M x)).card : ℝ) /
        Fintype.card Ω < 1 / 2 ^ 51 := by
  have h := (HctrH.thm1_hctrpp_concrete_hash ι M hM hcard).1
  exact (tweak_failure t ω' _ _ hunif h).trans_lt (pp_numeric_t t ht)

end PP

/-! ## Non-vacuity of `tweak_hctr2` -/

section Content
open HctrE

/-- The key of a cipher with permutation `π` and the fixed hash map `lamPoly 1 1`. -/
def tweakKey (π : Equiv.Perm F128) : HCTR2Key F128 1 :=
  { E := π, Einv := π.symm, L := 0, X := fun S _ => π (S + 1), c := 0, lam := lamPoly 1 1 }

/-- Non-vacuity of `tweak_hctr2`. (1) Over `GF(2^128)` the hypotheses hold together for the space
of all permutations used for every tweak (fully correlated tweaks, so no independence is needed),
and a permutation with `Δ < 2n` exists. (2) Without a fixed hash key the hidden subgroup changes
with the tweak: two keys over `GF(2)` with different hash maps have different subgroups. -/
theorem tweak_hctr2_content :
    ((∀ B : Finset (Equiv.Perm F128),
        (univ.filter fun ω : Equiv.Perm F128 => ω ∈ B).card * Fintype.card (Equiv.Perm F128) =
          B.card * Fintype.card (Equiv.Perm F128)) ∧
      (∀ π : Equiv.Perm F128, ⇑π = (tweakKey π).E) ∧
      (∀ π : Equiv.Perm F128, (tweakKey π).lam = lamPoly 1 1) ∧
      (∀ π : Equiv.Perm F128, Function.Injective (fun S => (tweakKey π).X S 0)) ∧
      (∃ π : Equiv.Perm F128, HctrC.deltaMax π < 2 * 128)) ∧
    (∃ k0 k1 : HCTR2Key (ZMod 2) 1, S2 k0 ≠ S2 k1) := by
  refine ⟨⟨?_, fun _ => rfl, fun _ => rfl, ?_, exists_good_perm⟩, ?_⟩
  · intro B
    have : (univ.filter fun ω : Equiv.Perm F128 => ω ∈ B) = B := by
      ext ω; simp
    rw [this]
  · intro π a b h
    have h' : π (a + 1) = π (b + 1) := h
    simpa using π.injective h'
  · let k0 : HCTR2Key (ZMod 2) 1 := ⟨id, id, 0, fun _ _ => 0, 0, lamPoly 1 0⟩
    let k1 : HCTR2Key (ZMod 2) 1 := ⟨id, id, 0, fun _ _ => 0, 0, lamPoly 1 1⟩
    refine ⟨k0, k1, fun h => ?_⟩
    have hmem : ((k0.lam (Pi.single 0 1), Pi.single 0 1) :
        ZMod 2 × (Fin 1 → ZMod 2)) ∈ S2 k0 := (mem_S2 k0).2 ⟨_, rfl⟩
    rw [h, mem_S2] at hmem
    obtain ⟨δ, hδ⟩ := hmem
    have h2 : δ = Pi.single 0 1 := congrArg Prod.snd hδ
    have h1 := congrArg Prod.fst hδ
    subst h2
    simp [k0, k1, lamPoly_one] at h1

end Content

end

end U07Z
