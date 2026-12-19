import U02C9_Iface
import U02C2_Content

/-!
# Adaptive classical reveal environment and birthday lower bound

This module constructs an explicit execution environment `revealEnv : ProgEnv` in which `GQ.read D`
returns `CollListG.table D f` at query cost `D.card` and all other query constructors return
input-independent values at cost `0`.

By an adaptive conditional-expectation induction over `QueryModel.Prog.CostLE`, we prove:
* Every program with query budget `T` succeeds in finding `j` pairwise disjoint 2-collisions of a
  uniformly random `f : Fin N → Fin M` with probability at most `1 / M + (3 T^2 / (2 j M))^j`,
  and at most `1 / M` whenever `T < 2 j`.
* `H_LZ (ProgAdm revealEnv)` holds in full generality (for every constant target probability `p₀ > 0`).
* The random-function collision lower bound of `[4, Theorem 12]` holds directly with constant `1 / 12`.
* `ProgAdm revealEnv` contains the `N`-query listing program (via `GQ.read Finset.univ`) as well as
  sublinear-query programs (such as a `2`-query pair-checking program).
-/

namespace U02C9

open Finset QueryModel QueryModel.Prog CollList CollListG CollListMain U02C2

/-! ### The reveal environment -/

/-- Agreement of `f` and `g` on `D` implies equality of `table D f` and `table D g`. -/
theorem table_congr_on {N M : ℕ} {D : Finset (Fin N)} {f g : Fin N → Fin M}
    (h : ∀ x ∈ D, f x = g x) : table D f = table D g := by
  have himg : D.image f = D.image g := Finset.image_congr h
  have hcls : ∀ u, cls D f u = cls D g u := fun u =>
    Finset.filter_congr fun x hx => by rw [h x hx]
  have hcl : CollList.classes D f = CollList.classes D g := by
    unfold CollList.classes
    rw [himg]
    exact Finset.filter_congr fun u _ => by
      have : D.filter (fun x => f x = u) = D.filter (fun x => g x = u) := hcls u
      rw [this]
  unfold table
  rw [hcl]
  exact Finset.image_congr fun u _ => by rw [hcls u]

/-- Projecting the `table` over the full domain onto preimage sets yields `U02C2.classes`. -/
theorem table_image_snd {N M : ℕ} (f : Fin N → Fin M) :
    (table (Finset.univ : Finset (Fin N)) f).image Prod.snd = U02C2.classes f := by
  classical
  ext c
  simp only [table, CollList.classes, CollList.cls, U02C2.classes, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨⟨u, s⟩, ⟨u', ⟨⟨x, rfl⟩, h2⟩, hpair⟩, rfl⟩
    injection hpair with hu hs
    subst hu; subst hs
    exact ⟨⟨f x, ⟨x, rfl⟩, rfl⟩, h2⟩
  · rintro ⟨⟨v, ⟨x, rfl⟩, rfl⟩, h2⟩
    exact ⟨(f x, Finset.univ.filter fun y => f y = f x),
      ⟨f x, ⟨⟨x, rfl⟩, h2⟩, rfl⟩, rfl⟩

/-- Execution environment where `GQ.read D` reveals `table D f` at cost `D.card` and all other queries
are input-independent at cost `0`. -/
noncomputable def revealEnv : ProgEnv where
  ans N M f q := match q with
    | .lvl _ => PMF.pure none
    | .test _ _ => PMF.pure false
    | .setup _ _ => PMF.pure ()
    | .grover _ _ => PMF.pure (∅ : Finset (Fin M × Finset (Fin N)))
    | .cert _ _ _ => PMF.pure none
    | .read D => PMF.pure (table D f)
  cost _ _ q := match q with
    | .read D => D.card
    | _ => 0
  zero_indep N M q hq f g := by
    cases q with
    | read D =>
      have hD : D = ∅ := Finset.card_eq_zero.1 hq
      subst hD
      simp only [table, CollList.classes, Finset.image_empty, Finset.filter_empty]
    | lvl _ => rfl
    | test _ _ => rfl
    | setup _ _ => rfl
    | grover _ _ => rfl
    | cert _ _ _ => rfl

/-- Deterministic evaluation of a `GProg` program in `revealEnv`. -/
noncomputable def evalDet {N M : ℕ} (f : Fin N → Fin M) :
    GProg (Fin N) (Fin M) (Out N) → Out N
  | Prog.pure a => a
  | Prog.query (.lvl _) k => evalDet f (k none)
  | Prog.query (.test _ _) k => evalDet f (k false)
  | Prog.query (.setup _ _) k => evalDet f (k ())
  | Prog.query (.grover _ _) k => evalDet f (k (∅ : Finset (Fin M × Finset (Fin N))))
  | Prog.query (.cert _ _ _) k => evalDet f (k none)
  | Prog.query (.read D) k => evalDet f (k (table D f))

theorem lawOut_revealEnv {N M : ℕ} (f : Fin N → Fin M) (p : GProg (Fin N) (Fin M) (Out N)) :
    lawOut (revealEnv.ans N M f) p = PMF.pure (evalDet f p) := by
  induction p with
  | pure a => rfl
  | query q k ih =>
    rw [lawOut_query]
    cases q with
    | lvl q' =>
      exact (PMF.pure_bind (α := GR (Fin N) (Fin M) (GQ.lvl q')) none
        (fun r => lawOut (revealEnv.ans N M f) (k r))).trans (ih none)
    | test D i =>
      exact (PMF.pure_bind (α := GR (Fin N) (Fin M) (GQ.test D i)) false
        (fun r => lawOut (revealEnv.ans N M f) (k r))).trans (ih false)
    | setup D i =>
      exact (PMF.pure_bind (α := GR (Fin N) (Fin M) (GQ.setup D i)) ()
        (fun r => lawOut (revealEnv.ans N M f) (k r))).trans (ih ())
    | grover D U =>
      exact (PMF.pure_bind (α := GR (Fin N) (Fin M) (GQ.grover D U))
        (∅ : Finset (Fin M × Finset (Fin N)))
        (fun r => lawOut (revealEnv.ans N M f) (k r))).trans
        (ih (∅ : Finset (Fin M × Finset (Fin N))))
    | cert D s i =>
      exact (PMF.pure_bind (α := GR (Fin N) (Fin M) (GQ.cert D s i)) none
        (fun r => lawOut (revealEnv.ans N M f) (k r))).trans (ih none)
    | read D =>
      exact (PMF.pure_bind (α := GR (Fin N) (Fin M) (GQ.read D)) (table D f)
        (fun r => lawOut (revealEnv.ans N M f) (k r))).trans (ih (table D f))

open Classical in
theorem prob_pure {α : Type*} [Fintype α] (a : α) (A : α → Prop) :
    prob (PMF.pure a) A = if A a then 1 else 0 := by
  unfold prob
  rw [Finset.sum_eq_single a]
  · simp [PMF.pure_apply]
  · intro b _ hba
    simp [PMF.pure_apply, hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-! ### Conditional averages over functions agreeing on a queried set -/

section CondAvg

open Classical

variable {N M : ℕ} [NeZero M]

/-- The set of functions `Fin N → Fin M` agreeing with `f₀` on `S`. -/
def agree (S : Finset (Fin N)) (f₀ : Fin N → Fin M) : Finset (Fin N → Fin M) :=
  Finset.univ.filter fun f => ∀ x ∈ S, f x = f₀ x

omit [NeZero M] in
theorem agree_empty (f₀ : Fin N → Fin M) : agree (∅ : Finset (Fin N)) f₀ = Finset.univ := by
  ext f; simp [agree]

omit [NeZero M] in
theorem card_agree (S : Finset (Fin N)) (f₀ : Fin N → Fin M) :
    (agree S f₀).card = M ^ (N - S.card) := by
  classical
  have ht : (Finset.univ : Finset ({x : Fin N // x ∉ S} → Fin M)).card = M ^ (N - S.card) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_fin, Fintype.card_fin]
  rw [← ht]
  refine Finset.card_nbij' (fun f i => f i.1)
    (fun g x => if hx : x ∈ S then f₀ x else g ⟨x, hx⟩) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro g _
    simp only [Finset.mem_coe, agree, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx; simp [hx]
  · intro f hf
    simp only [Finset.mem_coe, agree, Finset.mem_filter, Finset.mem_univ, true_and] at hf
    funext x
    by_cases hx : x ∈ S
    · simp [hx, hf x hx]
    · simp [hx]
  · intro g _
    funext i
    simp [i.2]

theorem card_agree_pos (S : Finset (Fin N)) (f₀ : Fin N → Fin M) :
    (0 : ℝ) < ((agree S f₀).card : ℝ) := by
  rw [card_agree]
  have hM : 0 < M := NeZero.pos M
  exact_mod_cast Nat.pow_pos hM

/-- Conditional expectation of `X` given that `f` agrees with `f₀` on `S`. -/
noncomputable def cAvg (S : Finset (Fin N)) (f₀ : Fin N → Fin M)
    (X : (Fin N → Fin M) → ℝ) : ℝ :=
  (∑ f ∈ agree S f₀, X f) / ((agree S f₀).card : ℝ)

omit [NeZero M] in
theorem cAvg_empty (f₀ : Fin N → Fin M) (X : (Fin N → Fin M) → ℝ) :
    cAvg (∅ : Finset (Fin N)) f₀ X = E X := by
  unfold cAvg E
  rw [agree_empty, Finset.card_univ]

theorem cAvg_const (S : Finset (Fin N)) (f₀ : Fin N → Fin M) (c : ℝ) :
    cAvg S f₀ (fun _ => c) = c := by
  unfold cAvg
  rw [Finset.sum_const, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (card_agree_pos S f₀).ne'

theorem cAvg_mono {S : Finset (Fin N)} {f₀ : Fin N → Fin M} {X Y : (Fin N → Fin M) → ℝ}
    (h : ∀ f ∈ agree S f₀, X f ≤ Y f) : cAvg S f₀ X ≤ cAvg S f₀ Y := by
  unfold cAvg
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum h) (card_agree_pos S f₀).le

omit [NeZero M] in
theorem cAvg_congr {S : Finset (Fin N)} {f₀ : Fin N → Fin M} {X Y : (Fin N → Fin M) → ℝ}
    (h : ∀ f ∈ agree S f₀, X f = Y f) : cAvg S f₀ X = cAvg S f₀ Y := by
  unfold cAvg
  rw [Finset.sum_congr rfl h]

omit [NeZero M] in
theorem agree_insert_update {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S) (f₀ : Fin N → Fin M)
    (y : Fin M) :
    agree (insert x S) (Function.update f₀ x y) = (agree S f₀).filter (fun f => f x = y) := by
  ext f
  simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · intro h
    refine ⟨fun z hz => ?_, ?_⟩
    · have hzx : z ≠ x := fun hEq => hx (hEq ▸ hz)
      simpa [Function.update_of_ne hzx] using h z (Or.inr hz)
    · simpa [Function.update_self] using h x (Or.inl rfl)
  · rintro ⟨hS, hfx⟩ z (rfl | hz)
    · simp [Function.update_self, hfx]
    · have hzx : z ≠ x := fun hEq => hx (hEq ▸ hz)
      simp [Function.update_of_ne hzx, hS z hz]

/-- One-point conditioning split: averaging over `agree S f₀` equals averaging over the value at `x ∉ S`
followed by averaging over `agree (insert x S) (Function.update f₀ x y)`. -/
theorem cAvg_split {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S) (f₀ : Fin N → Fin M)
    (X : (Fin N → Fin M) → ℝ) :
    cAvg S f₀ X = (∑ y : Fin M, cAvg (insert x S) (Function.update f₀ x y) X) / (M : ℝ) := by
  have hM : (0 : ℝ) < (M : ℝ) := card_fin_pos
  have hcard_ins : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hx
  have hle : S.card + 1 ≤ N := by
    have := Finset.card_le_univ (insert x S)
    rw [Fintype.card_fin, hcard_ins] at this
    exact this
  have hsub : N - S.card = (N - (S.card + 1)) + 1 := by omega
  have hcard_eq : ∀ y : Fin M,
      ((agree S f₀).card : ℝ) = (M : ℝ) * ((agree (insert x S) (Function.update f₀ x y)).card : ℝ) := by
    intro y
    rw [card_agree, card_agree, hcard_ins, hsub, pow_succ']
    push_cast; rfl
  have hsum : ∑ f ∈ agree S f₀, X f =
      ∑ y : Fin M, ∑ f ∈ agree (insert x S) (Function.update f₀ x y), X f := by
    have hfib : ∑ y : Fin M, ∑ f ∈ (agree S f₀).filter (fun f => f x = y), X f =
        ∑ f ∈ agree S f₀, X f :=
      Finset.sum_fiberwise (agree S f₀) (fun f => f x) X
    rw [← hfib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [agree_insert_update hx]
  unfold cAvg
  rw [hsum, Finset.sum_div, Finset.sum_div]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [hcard_eq y, div_div, mul_comm (M : ℝ)]

/-- Conditional probability that `f a = f b` when `a ∉ S` and `a ≠ b` equals `1 / M`. -/
theorem cAvg_eq_one_div {S : Finset (Fin N)} {f₀ : Fin N → Fin M} {a b : Fin N}
    (ha : a ∉ S) (hab : a ≠ b) :
    cAvg S f₀ (fun f => if f a = f b then (1 : ℝ) else 0) = 1 / (M : ℝ) := by
  have hM : (0 : ℝ) < (M : ℝ) := card_fin_pos
  have hcase : ∀ (S' : Finset (Fin N)) (g₀ : Fin N → Fin M), a ∉ S' → b ∈ S' →
      cAvg S' g₀ (fun f => if f a = f b then (1 : ℝ) else 0) = 1 / (M : ℝ) := by
    intro S' g₀ ha' hb'
    rw [cAvg_split ha']
    have hinner : ∀ y : Fin M,
        cAvg (insert a S') (Function.update g₀ a y) (fun f => if f a = f b then (1 : ℝ) else 0) =
          if y = g₀ b then (1 : ℝ) else 0 := by
      intro y
      rw [cAvg_congr (Y := fun _ => if y = g₀ b then (1 : ℝ) else 0)]
      · exact cAvg_const _ _ _
      · intro f hf
        simp only [agree, Finset.mem_filter, Finset.mem_univ, true_and] at hf
        have hfa : f a = y := by
          simpa [Function.update_self] using hf a (Finset.mem_insert_self a S')
        have hfb : f b = g₀ b := by
          simpa [Function.update_of_ne hab.symm] using hf b (Finset.mem_insert_of_mem hb')
        rw [hfa, hfb]
    rw [Finset.sum_congr rfl fun y _ => hinner y]
    rw [Finset.sum_eq_single (g₀ b)]
    · simp
    · intro y _ hy; simp [hy]
    · intro h; exact absurd (Finset.mem_univ _) h
  by_cases hb : b ∈ S
  · exact hcase S f₀ ha hb
  · rw [cAvg_split hb]
    have hstep : ∀ z : Fin M,
        cAvg (insert b S) (Function.update f₀ b z) (fun f => if f a = f b then (1 : ℝ) else 0) =
          1 / (M : ℝ) := fun z =>
      hcase (insert b S) (Function.update f₀ b z) (by simp [ha, hab]) (Finset.mem_insert_self b S)
    rw [Finset.sum_congr rfl fun z _ => hstep z, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp

/-! ### Maximum number of pairwise disjoint colliding pairs inside `S` -/

/-- `C` is a set of pairwise disjoint colliding pairs of `f` contained in `S`. -/
def IsDisjColl (S : Finset (Fin N)) (f : Fin N → Fin M) (C : Out N) : Prop :=
  (∀ e ∈ C, e ⊆ S ∧ e.card = 2 ∧ coll f e) ∧
  ∀ e ∈ C, ∀ e' ∈ C, e ≠ e' → Disjoint e e'

/-- Maximum number of pairwise disjoint colliding pairs of `f` inside `S`. -/
noncomputable def maxDisjColl (S : Finset (Fin N)) (f : Fin N → Fin M) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (Out N)).filter (IsDisjColl S f)).sup Finset.card

omit [NeZero M] in
theorem card_le_maxDisjColl {S : Finset (Fin N)} {f : Fin N → Fin M} {C : Out N}
    (hC : IsDisjColl S f C) : C.card ≤ maxDisjColl S f := by
  classical
  unfold maxDisjColl
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.2 ⟨Finset.mem_univ C, hC⟩)

omit [NeZero M] in
theorem maxDisjColl_le_iff {S : Finset (Fin N)} {f : Fin N → Fin M} {k : ℕ} :
    maxDisjColl S f ≤ k ↔ ∀ C : Out N, IsDisjColl S f C → C.card ≤ k := by
  classical
  unfold maxDisjColl
  rw [Finset.sup_le_iff]
  simp [Finset.mem_filter]

omit [NeZero M] in
theorem maxDisjColl_empty (f : Fin N → Fin M) : maxDisjColl (∅ : Finset (Fin N)) f = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [maxDisjColl_le_iff]
  intro C hC
  have hCe : C = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro e he
    have ⟨hsub, hc, _⟩ := hC.1 e he
    have : e = ∅ := Finset.subset_empty.1 hsub
    subst this; simp at hc
  simp [hCe]

omit [NeZero M] in
theorem two_mul_maxDisjColl_le (S : Finset (Fin N)) (f : Fin N → Fin M) :
    2 * maxDisjColl S f ≤ S.card := by
  classical
  have hle : maxDisjColl S f ≤ S.card / 2 := by
    rw [maxDisjColl_le_iff]
    intro C hC
    have hbi : C.biUnion id ⊆ S := Finset.biUnion_subset.2 fun e he => (hC.1 e he).1
    have hpd : (C : Set (Finset (Fin N))).PairwiseDisjoint id := fun e he e' he' hne =>
      hC.2 e (Finset.mem_coe.1 he) e' (Finset.mem_coe.1 he') hne
    have hcard : (C.biUnion id).card = 2 * C.card := by
      rw [Finset.card_biUnion hpd]
      have : ∑ e ∈ C, (id e).card = ∑ _e ∈ C, 2 :=
        Finset.sum_congr rfl fun e he => (hC.1 e he).2.1
      rw [this, Finset.sum_const, smul_eq_mul, mul_comm]
    have := Finset.card_le_card hbi
    omega
  omega

omit [NeZero M] in
theorem maxDisjColl_congr {S : Finset (Fin N)} {f g : Fin N → Fin M}
    (h : ∀ x ∈ S, f x = g x) : maxDisjColl S f = maxDisjColl S g := by
  have his : ∀ C, IsDisjColl S f C ↔ IsDisjColl S g C := by
    intro C
    unfold IsDisjColl
    refine and_congr_left fun _ => forall₂_congr fun e _ =>
      and_congr_right fun hsub => and_congr_right fun _ => ?_
    unfold coll
    exact forall₂_congr fun a ha => forall₂_congr fun b hb => by
      rw [h a (hsub ha), h b (hsub hb)]
  apply le_antisymm
  · rw [maxDisjColl_le_iff]; intro C hC; exact card_le_maxDisjColl ((his C).1 hC)
  · rw [maxDisjColl_le_iff]; intro C hC; exact card_le_maxDisjColl ((his C).2 hC)

omit [NeZero M] in
theorem maxDisjColl_mono {S T : Finset (Fin N)} (hST : S ⊆ T) (f : Fin N → Fin M) :
    maxDisjColl S f ≤ maxDisjColl T f := by
  rw [maxDisjColl_le_iff]
  intro C hC
  exact card_le_maxDisjColl ⟨fun e he => ⟨(hC.1 e he).1.trans hST, (hC.1 e he).2⟩, hC.2⟩

omit [NeZero M] in
theorem maxDisjColl_insert_le_succ {S : Finset (Fin N)} {x : Fin N} (hx : x ∉ S)
    (f : Fin N → Fin M) : maxDisjColl (insert x S) f ≤ maxDisjColl S f + 1 := by
  classical
  rw [maxDisjColl_le_iff]
  intro C hC
  have hsplit := Finset.card_filter_add_card_filter_not (s := C) (p := fun e => x ∈ e)
  have hle1 : (C.filter fun e => x ∈ e).card ≤ 1 := by
    refine Finset.card_le_one.2 fun e he e' he' => ?_
    rw [Finset.mem_filter] at he he'
    by_contra hne
    exact Finset.disjoint_left.1 (hC.2 e he.1 e' he'.1 hne) he.2 he'.2
  have hsub : IsDisjColl S f (C.filter fun e => x ∉ e) := by
    refine ⟨fun e he => ?_, fun e he e' he' hne =>
      hC.2 e (Finset.mem_filter.1 he).1 e' (Finset.mem_filter.1 he').1 hne⟩
    obtain ⟨heC, hxe⟩ := Finset.mem_filter.1 he
    obtain ⟨hins, hc, hcoll⟩ := hC.1 e heC
    refine ⟨fun z hz => ?_, hc, hcoll⟩
    rcases Finset.mem_insert.1 (hins hz) with rfl | hzS
    · exact absurd hz hxe
    · exact hzS
  have hle2 : (C.filter fun e => x ∉ e).card ≤ maxDisjColl S f := card_le_maxDisjColl hsub
  omega

omit [NeZero M] in
theorem maxDisjColl_insert_eq_of_notMem_image {S : Finset (Fin N)} {x : Fin N} (_hx : x ∉ S)
    {f : Fin N → Fin M} (himg : f x ∉ S.image f) :
    maxDisjColl (insert x S) f = maxDisjColl S f := by
  apply le_antisymm
  · rw [maxDisjColl_le_iff]
    intro C hC
    refine card_le_maxDisjColl ⟨fun e he => ?_, hC.2⟩
    obtain ⟨hins, hc, hcoll⟩ := hC.1 e he
    refine ⟨fun z hz => ?_, hc, hcoll⟩
    rcases Finset.mem_insert.1 (hins hz) with hzx | hzS
    · exfalso
      rw [hzx] at hz
      obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.1 hc
      have hxab : x = a ∨ x = b := by simpa [heq] using hz
      have hother : ∃ w ∈ e, w ≠ x := by
        rcases hxab with hxa | hxb
        · exact ⟨b, by simp [heq], fun h => hab (hxa.symm.trans h.symm)⟩
        · exact ⟨a, by simp [heq], fun h => hab (h.trans hxb)⟩
      obtain ⟨w, hwe, hwx⟩ := hother
      have hwS : w ∈ S := by
        rcases Finset.mem_insert.1 (hins hwe) with hwx' | hwS
        · exact absurd hwx' hwx
        · exact hwS
      have hfw : f w = f x := hcoll w hwe x hz
      exact himg (Finset.mem_image.2 ⟨w, hwS, hfw⟩)
    · exact hzS
  · exact maxDisjColl_mono (Finset.subset_insert x S) f

/-- Leaf bound: if `S` contains fewer than `j` disjoint colliding pairs of `f₀`, then any fixed output
`out` succeeds with conditional probability at most `1 / M`. -/
theorem cAvg_succ_leaf {S : Finset (Fin N)} {f₀ : Fin N → Fin M} {j : ℕ}
    (hsmall : maxDisjColl S f₀ < j) (out : Out N) :
    cAvg S f₀ (fun f => if Succ j f out then (1 : ℝ) else 0) ≤ 1 / (M : ℝ) := by
  classical
  by_cases hex : ∃ e ∈ out, e.card = 2 ∧ ¬ (e ⊆ S)
  · obtain ⟨e, he, hc, hnsub⟩ := hex
    rw [Finset.not_subset] at hnsub
    obtain ⟨a, hae, haS⟩ := hnsub
    obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.1 hc
    have ⟨b, hbe, hab⟩ : ∃ b ∈ ({u, v} : Finset (Fin N)), a ≠ b := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hae
      rcases hae with rfl | rfl
      · exact ⟨v, by simp, huv⟩
      · exact ⟨u, by simp, huv.symm⟩
    have hle : cAvg S f₀ (fun f => if Succ j f out then (1 : ℝ) else 0) ≤
        cAvg S f₀ (fun f => if f a = f b then (1 : ℝ) else 0) := by
      refine cAvg_mono fun f _ => ?_
      by_cases hs : Succ j f out
      · have hfab : f a = f b := (hs.2.1 {u, v} he).2 a hae b hbe
        simp [hs, hfab]
      · simp only [hs, ite_false]; split_ifs <;> norm_num
    exact hle.trans (le_of_eq (cAvg_eq_one_div haS hab))
  · push Not at hex
    have hzero : ∀ f ∈ agree S f₀, ¬ Succ j f out := by
      intro f hf hs
      have hfS : ∀ x ∈ S, f x = f₀ x := (Finset.mem_filter.1 hf).2
      have hdisj : IsDisjColl S f out :=
        ⟨fun e he => ⟨hex e he (hs.2.1 e he).1, hs.2.1 e he⟩, hs.2.2⟩
      have hle : out.card ≤ maxDisjColl S f₀ := by
        rw [← maxDisjColl_congr hfS]
        exact card_le_maxDisjColl hdisj
      have := hs.1
      omega
    rw [cAvg_congr (Y := fun _ => (0 : ℝ)) (fun f hf => by simp [hzero f hf]), cAvg_const]
    positivity

/-! ### The adaptive birthday bound recurrence -/

/-- Remaining pair-slot count `C(s + t, 2) - C(s, 2)`. -/
def delta (t s : ℕ) : ℕ := (s + t).choose 2 - s.choose 2

theorem delta_zero (s : ℕ) : delta 0 s = 0 := by simp [delta]

theorem delta_from_zero (t : ℕ) : delta t 0 = t.choose 2 := by simp [delta]

theorem delta_succ (t s : ℕ) : delta (t + 1) s = s + delta t (s + 1) := by
  unfold delta
  have h1 : s.choose 2 ≤ (s + 1).choose 2 := Nat.choose_le_choose 2 (Nat.le_succ s)
  have h2 : (s + 1).choose 2 ≤ (s + 1 + t).choose 2 := Nat.choose_le_choose 2 (Nat.le_add_right _ _)
  have h3 : (s + 1).choose 2 = s + s.choose 2 := by
    rw [Nat.choose_succ_succ' s 1, Nat.choose_one_right]
  have h4 : s + (t + 1) = s + 1 + t := by omega
  rw [h4]
  omega

theorem delta_mono_t {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (s : ℕ) : delta t₁ s ≤ delta t₂ s :=
  Nat.sub_le_sub_right (Nat.choose_le_choose 2 (by omega)) _

theorem add_pow_ge (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ∀ n : ℕ, b ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * b ^ n ≤ (a + b) ^ (n + 1)
  | 0 => by simp; linarith
  | n + 1 => by
    have ih := add_pow_ge a b ha hb n
    have hmul : (a + b) * (b ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * b ^ n) ≤ (a + b) ^ (n + 2) := by
      rw [show (a + b) ^ (n + 2) = (a + b) * (a + b) ^ (n + 1) by rw [pow_succ']]
      exact mul_le_mul_of_nonneg_left ih (add_nonneg ha hb)
    have hid : (a + b) * (b ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a * b ^ n) =
        b ^ (n + 2) + ((n + 2 : ℕ) : ℝ) * a * b ^ (n + 1) + ((n + 1 : ℕ) : ℝ) * a ^ 2 * b ^ n := by
      rw [pow_succ b (n + 1), pow_succ b n]
      push_cast; ring
    have hrem : 0 ≤ ((n + 1 : ℕ) : ℝ) * a ^ 2 * b ^ n := by positivity
    change b ^ (n + 2) + ((n + 2 : ℕ) : ℝ) * a * b ^ (n + 1) ≤ (a + b) ^ (n + 2)
    linarith

/-- Recursive upper bound for `r` remaining collisions in `t` queries starting from `s` revealed
positions. -/
noncomputable def B (M t s r : ℕ) : ℝ :=
  if r = 0 then 1
  else 1 / (M : ℝ) + ((delta t s : ℝ) ^ r) / ((r.factorial : ℝ) * (M : ℝ) ^ r)

theorem B_mono_t {M t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (s r : ℕ) : B M t₁ s r ≤ B M t₂ s r := by
  unfold B
  split_ifs with hr
  · exact le_rfl
  · gcongr
    exact_mod_cast delta_mono_t h s

theorem B_step {M : ℕ} [NeZero M] (t s n k : ℕ) (hks : k ≤ s) (hkM : k ≤ M) :
    (((M - k : ℕ) : ℝ) / (M : ℝ)) * B M t (s + 1) (n + 1) +
      ((k : ℝ) / (M : ℝ)) * B M t (s + 1) n ≤ B M (t + 1) s (n + 1) := by
  have hM : (0 : ℝ) < (M : ℝ) := card_fin_pos
  have hks' : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hks
  have hMk : ((M - k : ℕ) : ℝ) = (M : ℝ) - (k : ℝ) := Nat.cast_sub hkM
  have hMk_le : ((M - k : ℕ) : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hM, hMk]; linarith [Nat.cast_nonneg (α := ℝ) k]
  have hk_le : (k : ℝ) / (M : ℝ) ≤ (s : ℝ) / (M : ℝ) :=
    div_le_div_of_nonneg_right hks' hM.le
  have hD : (delta (t + 1) s : ℝ) = (s : ℝ) + (delta t (s + 1) : ℝ) := by
    rw [delta_succ]; push_cast; rfl
  cases n with
  | zero =>
    have hB1 : B M t (s + 1) 1 = 1 / (M : ℝ) + (delta t (s + 1) : ℝ) / (M : ℝ) := by
      unfold B; simp
    have hB0 : B M t (s + 1) 0 = 1 := by unfold B; simp
    have hB2 : B M (t + 1) s 1 = 1 / (M : ℝ) + ((s : ℝ) + (delta t (s + 1) : ℝ)) / (M : ℝ) := by
      unfold B; simp [hD]
    change (((M - k : ℕ) : ℝ) / (M : ℝ)) * B M t (s + 1) 1 +
      ((k : ℝ) / (M : ℝ)) * B M t (s + 1) 0 ≤ B M (t + 1) s 1
    rw [hB1, hB0, hB2]
    have hnn : 0 ≤ 1 / (M : ℝ) + (delta t (s + 1) : ℝ) / (M : ℝ) := by positivity
    have h1 : (((M - k : ℕ) : ℝ) / (M : ℝ)) * (1 / (M : ℝ) + (delta t (s + 1) : ℝ) / (M : ℝ)) ≤
        1 / (M : ℝ) + (delta t (s + 1) : ℝ) / (M : ℝ) := by
      simpa using mul_le_mul_of_nonneg_right hMk_le hnn
    have h2 : (k : ℝ) / (M : ℝ) * 1 ≤ (s : ℝ) / (M : ℝ) := by linarith
    have h3 : ((s : ℝ) + (delta t (s + 1) : ℝ)) / (M : ℝ) =
        (s : ℝ) / (M : ℝ) + (delta t (s + 1) : ℝ) / (M : ℝ) := add_div _ _ _
    linarith
  | succ m =>
    have hB1 : B M t (s + 1) (m + 2) =
        1 / (M : ℝ) + ((delta t (s + 1) : ℝ) ^ (m + 2)) / (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)) := by
      unfold B; simp
    have hB2 : B M t (s + 1) (m + 1) =
        1 / (M : ℝ) + ((delta t (s + 1) : ℝ) ^ (m + 1)) / (((m + 1).factorial : ℝ) * (M : ℝ) ^ (m + 1)) := by
      unfold B; simp
    have hB3 : B M (t + 1) s (m + 2) =
        1 / (M : ℝ) + (((s : ℝ) + (delta t (s + 1) : ℝ)) ^ (m + 2)) /
          (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)) := by
      unfold B; simp [hD]
    change (((M - k : ℕ) : ℝ) / (M : ℝ)) * B M t (s + 1) (m + 2) +
      ((k : ℝ) / (M : ℝ)) * B M t (s + 1) (m + 1) ≤ B M (t + 1) s (m + 2)
    rw [hB1, hB2, hB3]
    set D : ℝ := (delta t (s + 1) : ℝ)
    have hD0 : 0 ≤ D := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
    have hfac1 : (0 : ℝ) < ((m + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (m + 1)
    have hfac2 : ((m + 2).factorial : ℝ) = ((m + 2 : ℕ) : ℝ) * ((m + 1).factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hsum1 : (((M - k : ℕ) : ℝ) / (M : ℝ)) * (1 / (M : ℝ)) +
        ((k : ℝ) / (M : ℝ)) * (1 / (M : ℝ)) = 1 / (M : ℝ) := by
      rw [hMk]; field_simp; ring
    have hterm1 : (((M - k : ℕ) : ℝ) / (M : ℝ)) *
        (D ^ (m + 2) / (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2))) ≤
        D ^ (m + 2) / (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)) := by
      simpa using mul_le_mul_of_nonneg_right hMk_le (by positivity :
        0 ≤ D ^ (m + 2) / (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)))
    have hterm2 : ((k : ℝ) / (M : ℝ)) *
        (D ^ (m + 1) / (((m + 1).factorial : ℝ) * (M : ℝ) ^ (m + 1))) ≤
        ((s : ℝ) / (M : ℝ)) *
        (D ^ (m + 1) / (((m + 1).factorial : ℝ) * (M : ℝ) ^ (m + 1))) :=
      mul_le_mul_of_nonneg_right hk_le (by positivity)
    have hrewrite :
        D ^ (m + 2) / (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)) +
          ((s : ℝ) / (M : ℝ)) * (D ^ (m + 1) / (((m + 1).factorial : ℝ) * (M : ℝ) ^ (m + 1))) =
        (D ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * (s : ℝ) * D ^ (m + 1)) /
          (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)) := by
      rw [hfac2, pow_succ (M : ℝ) (m + 1)]
      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
      field_simp
    have hpow := add_pow_ge (s : ℝ) D hs0 hD0 (m + 1)
    have hdiv : (D ^ (m + 2) + ((m + 2 : ℕ) : ℝ) * (s : ℝ) * D ^ (m + 1)) /
        (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)) ≤
        ((s : ℝ) + D) ^ (m + 2) / (((m + 2).factorial : ℝ) * (M : ℝ) ^ (m + 2)) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    linarith

/-- Averaging `B` over one newly revealed position `x ∉ S`. -/
theorem cAvg_reveal_finset_B {j : ℕ} {φ : (Fin N → Fin M) → ℝ} (D' : Finset (Fin N)) :
    ∀ (S : Finset (Fin N)) (t : ℕ) (f₀ : Fin N → Fin M),
      Disjoint S D' → D'.card ≤ t →
      (∀ f₁, (∀ x ∈ S, f₁ x = f₀ x) →
        cAvg (S ∪ D') f₁ φ ≤ B M (t - D'.card) (S ∪ D').card (j - maxDisjColl (S ∪ D') f₁)) →
      cAvg S f₀ φ ≤ B M t S.card (j - maxDisjColl S f₀) := by
  classical
  refine Finset.induction_on D' ?_ ?_
  · intro S t f₀ _ _ hb
    simpa using hb f₀ (fun _ _ => rfl)
  · intro x E hxE ih S t f₀ hdisj ht hb
    have hxS : x ∉ S := fun h => Finset.disjoint_left.1 hdisj h (Finset.mem_insert_self x E)
    have hdisj' : Disjoint (insert x S) E := by
      rw [Finset.disjoint_left]
      intro z hz hE
      rcases Finset.mem_insert.1 hz with rfl | hzS
      · exact hxE hE
      · exact Finset.disjoint_left.1 hdisj hzS (Finset.mem_insert_of_mem hE)
    have hcard_ins : (insert x E).card = E.card + 1 := Finset.card_insert_of_notMem hxE
    have hEt : E.card ≤ t - 1 := by omega
    have hsub_eq : t - 1 - E.card = t - (insert x E).card := by omega
    have hunion : insert x S ∪ E = S ∪ insert x E := by
      ext z; simp [Finset.mem_union, Finset.mem_insert]
    rw [cAvg_split hxS]
    have hstep : ∀ y : Fin M,
        cAvg (insert x S) (Function.update f₀ x y) φ ≤
          B M (t - 1) (S.card + 1) (j - maxDisjColl (insert x S) (Function.update f₀ x y)) := by
      intro y
      have hcardS : (insert x S).card = S.card + 1 := Finset.card_insert_of_notMem hxS
      rw [← hcardS]
      refine ih (insert x S) (t - 1) (Function.update f₀ x y) hdisj' hEt ?_
      intro f₁ hf₁
      rw [hunion, hsub_eq]
      refine hb f₁ fun z hz => ?_
      have hzx : z ≠ x := fun hEq => hxS (hEq ▸ hz)
      simpa [Function.update_of_ne hzx] using hf₁ z (Finset.mem_insert_of_mem hz)
    have hM : (0 : ℝ) < (M : ℝ) := card_fin_pos
    have havg : (∑ y : Fin M, cAvg (insert x S) (Function.update f₀ x y) φ) / (M : ℝ) ≤
        (∑ y : Fin M, B M (t - 1) (S.card + 1)
          (j - maxDisjColl (insert x S) (Function.update f₀ x y))) / (M : ℝ) :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hstep y) hM.le
    refine havg.trans ?_
    have hmono_y : ∀ y : Fin M,
        maxDisjColl S f₀ ≤ maxDisjColl (insert x S) (Function.update f₀ x y) := by
      intro y
      have hagree : ∀ z ∈ S, f₀ z = Function.update f₀ x y z := fun z hz => by
        have hzx : z ≠ x := fun hEq => hxS (hEq ▸ hz)
        simp [Function.update_of_ne hzx]
      rw [maxDisjColl_congr hagree]
      exact maxDisjColl_mono (Finset.subset_insert x S) _
    have hle_succ_y : ∀ y : Fin M,
        maxDisjColl (insert x S) (Function.update f₀ x y) ≤ maxDisjColl S f₀ + 1 := by
      intro y
      have hagree : ∀ z ∈ S, Function.update f₀ x y z = f₀ z := fun z hz => by
        have hzx : z ≠ x := fun hEq => hxS (hEq ▸ hz)
        simp [Function.update_of_ne hzx]
      calc maxDisjColl (insert x S) (Function.update f₀ x y)
          ≤ maxDisjColl S (Function.update f₀ x y) + 1 := maxDisjColl_insert_le_succ hxS _
        _ = maxDisjColl S f₀ + 1 := by rw [maxDisjColl_congr hagree]
    rcases Nat.eq_zero_or_pos (j - maxDisjColl S f₀) with hr0 | hrpos
    · have hzero_y : ∀ y : Fin M,
          j - maxDisjColl (insert x S) (Function.update f₀ x y) = 0 := fun y => by
        have := hmono_y y; omega
      simp_rw [hzero_y]
      simp only [B, ite_true]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
        div_self hM.ne', hr0]
      simp
    · obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.1 hrpos)
      rw [hn]
      set Inc : Finset (Fin M) :=
        Finset.univ.filter fun y =>
          maxDisjColl (insert x S) (Function.update f₀ x y) ≠ maxDisjColl S f₀
      have hInc_sub : Inc ⊆ S.image f₀ := by
        intro y hy
        have hne := (Finset.mem_filter.1 hy).2
        by_contra hnot
        have himg_eq : S.image (Function.update f₀ x y) = S.image f₀ :=
          Finset.image_congr fun z hz => by
            have hzx : z ≠ x := fun hEq => hxS (hEq ▸ hz)
            simp [Function.update_of_ne hzx]
        have hnot' : Function.update f₀ x y x ∉ S.image (Function.update f₀ x y) := by
          rw [Function.update_self, himg_eq]; exact hnot
        have heq1 := maxDisjColl_insert_eq_of_notMem_image hxS hnot'
        have heq2 : maxDisjColl S (Function.update f₀ x y) = maxDisjColl S f₀ :=
          maxDisjColl_congr fun z hz => by
            have hzx : z ≠ x := fun hEq => hxS (hEq ▸ hz)
            simp [Function.update_of_ne hzx]
        exact hne (heq1.trans heq2)
      have hks : Inc.card ≤ S.card :=
        (Finset.card_le_card hInc_sub).trans Finset.card_image_le
      have hkM : Inc.card ≤ M := by
        simpa [Fintype.card_fin] using Finset.card_le_univ Inc
      have hsum_split :
          ∑ y : Fin M, B M (t - 1) (S.card + 1)
            (j - maxDisjColl (insert x S) (Function.update f₀ x y)) =
          ((M - Inc.card : ℕ) : ℝ) * B M (t - 1) (S.card + 1) (n + 1) +
            (Inc.card : ℝ) * B M (t - 1) (S.card + 1) n := by
        rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
          (p := fun y : Fin M => y ∈ Inc)]
        have h1 : ∑ y ∈ Finset.univ.filter (fun y : Fin M => y ∈ Inc),
            B M (t - 1) (S.card + 1) (j - maxDisjColl (insert x S) (Function.update f₀ x y)) =
            (Inc.card : ℝ) * B M (t - 1) (S.card + 1) n := by
          have hfilt : Finset.univ.filter (fun y : Fin M => y ∈ Inc) = Inc := by
            ext y; simp
          rw [hfilt]
          have hcongr : ∀ y ∈ Inc,
              j - maxDisjColl (insert x S) (Function.update f₀ x y) = n := by
            intro y hy
            have hne := (Finset.mem_filter.1 hy).2
            have hlo := hmono_y y
            have hhi := hle_succ_y y
            omega
          rw [Finset.sum_congr rfl fun y hy => by rw [hcongr y hy], Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ y ∈ Finset.univ.filter (fun y : Fin M => y ∉ Inc),
            B M (t - 1) (S.card + 1) (j - maxDisjColl (insert x S) (Function.update f₀ x y)) =
            ((M - Inc.card : ℕ) : ℝ) * B M (t - 1) (S.card + 1) (n + 1) := by
          have hcongr : ∀ y ∈ Finset.univ.filter (fun y : Fin M => y ∉ Inc),
              j - maxDisjColl (insert x S) (Function.update f₀ x y) = n + 1 := by
            intro y hy
            have hnot : y ∉ Inc := (Finset.mem_filter.1 hy).2
            have heq : maxDisjColl (insert x S) (Function.update f₀ x y) = maxDisjColl S f₀ := by
              by_contra hne
              exact hnot (Finset.mem_filter.2 ⟨Finset.mem_univ y, hne⟩)
            rw [heq, hn]
          have hcard_not : (Finset.univ.filter (fun y : Fin M => y ∉ Inc)).card = M - Inc.card := by
            have := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin M)))
              (p := fun y => y ∈ Inc)
            have hfilt : Finset.univ.filter (fun y : Fin M => y ∈ Inc) = Inc := by ext y; simp
            rw [hfilt, Finset.card_univ, Fintype.card_fin] at this
            omega
          rw [Finset.sum_congr rfl fun y hy => by rw [hcongr y hy], Finset.sum_const, hcard_not,
            nsmul_eq_mul]
        rw [h1, h2, add_comm]
      rw [hsum_split, add_div, mul_div_right_comm, mul_div_right_comm]
      have ht1 : t - 1 + 1 = t := by omega
      have hst := B_step (M := M) (t - 1) S.card n Inc.card hks hkM
      rwa [ht1] at hst

/-- Averaging a constant bound over a newly revealed set `D'` disjoint from `S`. -/
theorem cAvg_reveal_finset_const {φ : (Fin N → Fin M) → ℝ} {c : ℝ} (D' : Finset (Fin N)) :
    ∀ (S : Finset (Fin N)) (f₀ : Fin N → Fin M),
      Disjoint S D' →
      (∀ f₁, (∀ x ∈ S, f₁ x = f₀ x) → cAvg (S ∪ D') f₁ φ ≤ c) →
      cAvg S f₀ φ ≤ c := by
  classical
  refine Finset.induction_on D' ?_ ?_
  · intro S f₀ _ hb; simpa using hb f₀ (fun _ _ => rfl)
  · intro x E hxE ih S f₀ hdisj hb
    have hxS : x ∉ S := fun h => Finset.disjoint_left.1 hdisj h (Finset.mem_insert_self x E)
    have hdisj' : Disjoint (insert x S) E := by
      rw [Finset.disjoint_left]
      intro z hz hE
      rcases Finset.mem_insert.1 hz with rfl | hzS
      · exact hxE hE
      · exact Finset.disjoint_left.1 hdisj hzS (Finset.mem_insert_of_mem hE)
    have hunion : insert x S ∪ E = S ∪ insert x E := by
      ext z; simp [Finset.mem_union, Finset.mem_insert]
    have hM : (0 : ℝ) < (M : ℝ) := card_fin_pos
    rw [cAvg_split hxS]
    have hstep : ∀ y : Fin M, cAvg (insert x S) (Function.update f₀ x y) φ ≤ c := by
      intro y
      refine ih (insert x S) (Function.update f₀ x y) hdisj' ?_
      intro f₁ hf₁
      rw [hunion]
      refine hb f₁ fun z hz => ?_
      have hzx : z ≠ x := fun hEq => hxS (hEq ▸ hz)
      simpa [Function.update_of_ne hzx] using hf₁ z (Finset.mem_insert_of_mem hz)
    calc (∑ y : Fin M, cAvg (insert x S) (Function.update f₀ x y) φ) / (M : ℝ)
        ≤ (∑ _y : Fin M, c) / (M : ℝ) :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun y _ => hstep y) hM.le
      _ = c := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact mul_div_cancel_left₀ _ hM.ne'

/-! ### Adaptive induction over `GProg` programs in `revealEnv` -/

theorem cAvg_evalDet_le_B {p : GProg (Fin N) (Fin M) (Out N)} {t : ℕ}
    (h : CostLE (revealEnv.cost N M) p t) (j : ℕ) :
    ∀ (S : Finset (Fin N)) (f₀ : Fin N → Fin M),
      cAvg S f₀ (fun f => if Succ j f (evalDet f p) then (1 : ℝ) else 0) ≤
        B M t S.card (j - maxDisjColl S f₀) := by
  classical
  induction h with
  | pure a t =>
    intro S f₀
    rcases Nat.eq_zero_or_pos (j - maxDisjColl S f₀) with hr0 | hrpos
    · rw [hr0]; simp only [B, ite_true]
      calc cAvg S f₀ (fun f => if Succ j f a then (1 : ℝ) else 0)
          ≤ cAvg S f₀ (fun _ => (1 : ℝ)) := cAvg_mono fun f _ => by split_ifs <;> norm_num
        _ = 1 := cAvg_const S f₀ 1
    · have hlt : maxDisjColl S f₀ < j := by omega
      have hleaf := cAvg_succ_leaf (M := M) hlt a
      have hrne : j - maxDisjColl S f₀ ≠ 0 := by omega
      refine hleaf.trans ?_
      unfold B
      simp only [hrne, ite_false]
      have : (0 : ℝ) ≤ ((delta t S.card : ℝ) ^ (j - maxDisjColl S f₀)) /
          (((j - maxDisjColl S f₀).factorial : ℝ) * (M : ℝ) ^ (j - maxDisjColl S f₀)) := by
        positivity
      linarith
  | query q k t hq hk ih =>
    intro S f₀
    cases q with
    | lvl q' =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.lvl q') k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k none)) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.lvl q') k) = evalDet f (k none) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k none)) <;> simp [he, hs]
      have hih := ih none S f₀
      have hcost : t - revealEnv.cost N M (GQ.lvl q') = t := by simp [revealEnv]
      rw [hcost] at hih
      rwa [hcongr]
    | test D i =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.test D i) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k false)) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.test D i) k) = evalDet f (k false) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k false)) <;> simp [he, hs]
      have hih := ih false S f₀
      have hcost : t - revealEnv.cost N M (GQ.test D i) = t := by simp [revealEnv]
      rw [hcost] at hih
      rwa [hcongr]
    | setup D i =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.setup D i) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k ())) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.setup D i) k) = evalDet f (k ()) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k ())) <;> simp [he, hs]
      have hih := ih () S f₀
      have hcost : t - revealEnv.cost N M (GQ.setup D i) = t := by simp [revealEnv]
      rw [hcost] at hih
      rwa [hcongr]
    | grover D U =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.grover D U) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k (∅ : Finset (Fin M × Finset (Fin N))))) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.grover D U) k) =
              evalDet f (k (∅ : Finset (Fin M × Finset (Fin N)))) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k (∅ : Finset (Fin M × Finset (Fin N))))) <;>
            simp [he, hs]
      have hih := ih (∅ : Finset (Fin M × Finset (Fin N))) S f₀
      have hcost : t - revealEnv.cost N M (GQ.grover D U) = t := by simp [revealEnv]
      rw [hcost] at hih
      rwa [hcongr]
    | cert D s i =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.cert D s i) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k none)) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.cert D s i) k) = evalDet f (k none) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k none)) <;> simp [he, hs]
      have hih := ih none S f₀
      have hcost : t - revealEnv.cost N M (GQ.cert D s i) = t := by simp [revealEnv]
      rw [hcost] at hih
      rwa [hcongr]
    | read D =>
      have hDt : D.card ≤ t := hq
      set D' : Finset (Fin N) := D \ S
      have hdisj : Disjoint S D' := Finset.disjoint_sdiff
      have hD't : D'.card ≤ t := (Finset.card_le_card Finset.sdiff_subset).trans hDt
      refine cAvg_reveal_finset_B D' S t f₀ hdisj hD't ?_
      intro f₁ _
      have hcongr : cAvg (S ∪ D') f₁
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.read D) k)) then (1 : ℝ) else 0) =
          cAvg (S ∪ D') f₁ (fun f => if Succ j f (evalDet f (k (table D f₁))) then (1 : ℝ) else 0) := by
        refine cAvg_congr fun f hf => ?_
        have hDsub : D ⊆ S ∪ D' := by
          intro x hx
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_left _ hxS
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxS⟩)
        have htab : table D f = table D f₁ :=
          table_congr_on fun x hx => (Finset.mem_filter.1 hf).2 x (hDsub hx)
        simp only [evalDet, htab]
      rw [hcongr]
      have hsub_le : t - D.card ≤ t - D'.card :=
        Nat.sub_le_sub_left (Finset.card_le_card Finset.sdiff_subset) t
      exact (ih (table D f₁) (S ∪ D') f₁).trans (B_mono_t hsub_le _ _)

theorem cAvg_evalDet_le_invM {p : GProg (Fin N) (Fin M) (Out N)} {t : ℕ}
    (h : CostLE (revealEnv.cost N M) p t) (j : ℕ) :
    ∀ (S : Finset (Fin N)) (f₀ : Fin N → Fin M), S.card + t < 2 * j →
      cAvg S f₀ (fun f => if Succ j f (evalDet f p) then (1 : ℝ) else 0) ≤ 1 / (M : ℝ) := by
  classical
  induction h with
  | pure a t =>
    intro S f₀ hst
    have h2 := two_mul_maxDisjColl_le S f₀
    have hlt : maxDisjColl S f₀ < j := by omega
    exact cAvg_succ_leaf (M := M) hlt a
  | query q k t hq hk ih =>
    intro S f₀ hst
    cases q with
    | lvl q' =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.lvl q') k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k none)) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.lvl q') k) = evalDet f (k none) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k none)) <;> simp [he, hs]
      rw [hcongr]
      exact ih none S f₀ (by simpa [revealEnv] using hst)
    | test D i =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.test D i) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k false)) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.test D i) k) = evalDet f (k false) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k false)) <;> simp [he, hs]
      rw [hcongr]
      exact ih false S f₀ (by simpa [revealEnv] using hst)
    | setup D i =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.setup D i) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k ())) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.setup D i) k) = evalDet f (k ()) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k ())) <;> simp [he, hs]
      rw [hcongr]
      exact ih () S f₀ (by simpa [revealEnv] using hst)
    | grover D U =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.grover D U) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k (∅ : Finset (Fin M × Finset (Fin N))))) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.grover D U) k) =
              evalDet f (k (∅ : Finset (Fin M × Finset (Fin N)))) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k (∅ : Finset (Fin M × Finset (Fin N))))) <;>
            simp [he, hs]
      rw [hcongr]
      exact ih (∅ : Finset (Fin M × Finset (Fin N))) S f₀ (by simpa [revealEnv] using hst)
    | cert D s i =>
      have hcongr : cAvg S f₀
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.cert D s i) k)) then (1 : ℝ) else 0) =
          cAvg S f₀ (fun f => if Succ j f (evalDet f (k none)) then (1 : ℝ) else 0) :=
        cAvg_congr fun f _ => by
          have he : evalDet f (Prog.query (GQ.cert D s i) k) = evalDet f (k none) := by simp only [evalDet]
          by_cases hs : Succ j f (evalDet f (k none)) <;> simp [he, hs]
      rw [hcongr]
      exact ih none S f₀ (by simpa [revealEnv] using hst)
    | read D =>
      have hcost : revealEnv.cost N M (GQ.read D) = D.card := rfl
      have hDt : D.card ≤ t := hq
      set D' : Finset (Fin N) := D \ S
      have hdisj : Disjoint S D' := Finset.disjoint_sdiff
      have hcard_u : (S ∪ D').card = S.card + D'.card := Finset.card_union_of_disjoint hdisj
      have hD'le : D'.card ≤ D.card := Finset.card_le_card Finset.sdiff_subset
      refine cAvg_reveal_finset_const D' S f₀ hdisj ?_
      intro f₁ _
      have hcongr : cAvg (S ∪ D') f₁
          (fun f => if Succ j f (evalDet f (Prog.query (GQ.read D) k)) then (1 : ℝ) else 0) =
          cAvg (S ∪ D') f₁ (fun f => if Succ j f (evalDet f (k (table D f₁))) then (1 : ℝ) else 0) := by
        refine cAvg_congr fun f hf => ?_
        have hDsub : D ⊆ S ∪ D' := by
          intro x hx
          by_cases hxS : x ∈ S
          · exact Finset.mem_union_left _ hxS
          · exact Finset.mem_union_right _ (Finset.mem_sdiff.2 ⟨hx, hxS⟩)
        have htab : table D f = table D f₁ :=
          table_congr_on fun x hx => (Finset.mem_filter.1 hf).2 x (hDsub hx)
        simp only [evalDet, htab]
      rw [hcongr]
      exact ih (table D f₁) (S ∪ D') f₁ (by omega)

/-! ### Closed-form birthday bound and `[4, Theorem 12]` for `ProgAdm revealEnv` -/

theorem pow_div_factorial_le_three_pow (j : ℕ) :
    ((j : ℝ) ^ j) / (j.factorial : ℝ) ≤ (3 : ℝ) ^ j := by
  have hsum := Real.sum_le_exp_of_nonneg (by positivity : (0 : ℝ) ≤ (j : ℝ)) (j + 1)
  have hsingle : ((j : ℝ) ^ j) / (j.factorial : ℝ) ≤
      ∑ i ∈ Finset.range (j + 1), (j : ℝ) ^ i / (i.factorial : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => (j : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ => by positivity) (Finset.mem_range.2 (Nat.lt_succ_self j))
  have hexp : Real.exp (j : ℝ) = (Real.exp 1) ^ j := by
    rw [← mul_one (j : ℝ), Real.exp_nat_mul]
  have he3 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  calc ((j : ℝ) ^ j) / (j.factorial : ℝ) ≤ Real.exp (j : ℝ) := hsingle.trans hsum
    _ = (Real.exp 1) ^ j := hexp
    _ ≤ (3 : ℝ) ^ j := pow_le_pow_left₀ (Real.exp_nonneg 1) he3 j

theorem B_zero_le {T j : ℕ} (hj : 1 ≤ j) :
    B M T 0 j ≤ 1 / (M : ℝ) + (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j := by
  have hjpos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hM : (0 : ℝ) < (M : ℝ) := card_fin_pos
  have hjne : j ≠ 0 := by omega
  unfold B
  simp only [hjne, ite_false, delta_from_zero]
  have hch : ((T.choose 2 : ℕ) : ℝ) ≤ (T : ℝ) ^ 2 / 2 := by
    rw [Nat.cast_choose_two]
    nlinarith [Nat.cast_nonneg (α := ℝ) T]
  have hfac : (1 : ℝ) / (j.factorial : ℝ) ≤ (3 : ℝ) ^ j / (j : ℝ) ^ j := by
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos j) (pow_pos hjpos j), one_mul]
    have h := pow_div_factorial_le_three_pow j
    rw [div_le_iff₀ (by exact_mod_cast Nat.factorial_pos j)] at h
    linarith
  have hpow_ch : ((T.choose 2 : ℕ) : ℝ) ^ j ≤ ((T : ℝ) ^ 2 / 2) ^ j :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hch j
  have hmain : ((T.choose 2 : ℕ) : ℝ) ^ j / ((j.factorial : ℝ) * (M : ℝ) ^ j) ≤
      (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j := by
    calc ((T.choose 2 : ℕ) : ℝ) ^ j / ((j.factorial : ℝ) * (M : ℝ) ^ j)
        = (((T.choose 2 : ℕ) : ℝ) ^ j / (M : ℝ) ^ j) * (1 / (j.factorial : ℝ)) := by ring
      _ ≤ (((T : ℝ) ^ 2 / 2) ^ j / (M : ℝ) ^ j) * ((3 : ℝ) ^ j / (j : ℝ) ^ j) :=
          mul_le_mul (div_le_div_of_nonneg_right hpow_ch (by positivity)) hfac
            (by positivity) (by positivity)
      _ = (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j := by
          rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow]
          field_simp
  linarith

/-- Information-theoretic birthday bound for `ProgAdm revealEnv`. -/
theorem succProb_revealEnv_le {j T : ℕ} (hj : 1 ≤ j)
    {law : (Fin N → Fin M) → PMF (Out N)} (hA : ProgAdm revealEnv N M T law) :
    succProb j law ≤ 1 / (M : ℝ) + (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j ∧
    (T < 2 * j → succProb j law ≤ 1 / (M : ℝ)) := by
  obtain ⟨p, hp, hlaw⟩ := hA
  let f₀ : Fin N → Fin M := fun _ => ⟨0, NeZero.pos M⟩
  have hrew : succProb j law =
      cAvg (∅ : Finset (Fin N)) f₀ (fun f => if Succ j f (evalDet f p) then (1 : ℝ) else 0) := by
    rw [cAvg_empty]
    unfold succProb
    congr 1; funext f
    rw [hlaw f, lawOut_revealEnv, prob_pure]
  rw [hrew]
  refine ⟨?_, ?_⟩
  · have h1 := cAvg_evalDet_le_B hp j ∅ f₀
    rw [maxDisjColl_empty, Nat.sub_zero, Finset.card_empty] at h1
    exact h1.trans (B_zero_le hj)
  · intro hT
    have h1 := cAvg_evalDet_le_invM hp j ∅ f₀ (by simpa using hT)
    exact h1

theorem succProb_le_one (j : ℕ) (law : (Fin N → Fin M) → PMF (Out N)) :
    succProb j law ≤ 1 := by
  unfold succProb
  calc E (fun g : Fin N → Fin M => prob (law g) (Succ j g))
      ≤ E (fun _ : Fin N → Fin M => (1 : ℝ)) := E_mono fun g => by
        classical
        unfold prob
        calc ∑ a, (if Succ j g a then (law g a).toReal else 0)
            ≤ ∑ a, (law g a).toReal := Finset.sum_le_sum fun a _ => by
              split_ifs <;> simp
          _ = 1 := sum_toReal_pmf (law g)
    _ = 1 := E_const 1

end CondAvg

/-- Helper inequality: for `0 < j ≤ M`, `(j^(2/3) * M^(1/3))^2 ≤ j * M`. -/
theorem rpow_two_thirds_sq_le {j M : ℝ} (hj : 0 < j) (hM : 0 < M) (hjM : j ≤ M) :
    (j ^ ((2 : ℝ) / 3) * M ^ ((1 : ℝ) / 3)) ^ 2 ≤ j * M := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  have h3 := (balance_identities hj hM).1
  have hlhs : ((j ^ ((2 : ℝ) / 3) * M ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 = (j ^ 2 * M) ^ 2 := by
    rw [← pow_mul, mul_comm 2 3, pow_mul, h3]
  rw [hlhs]
  have h1 : (j ^ 2 * M) ^ 2 = j ^ 3 * M ^ 2 * j := by ring
  have h2 : (j * M) ^ 3 = j ^ 3 * M ^ 2 * M := by ring
  rw [h1, h2]
  exact mul_le_mul_of_nonneg_left hjM (by positivity)

/-- Helper inequality: for `0 < M ≤ j`, `j^(2/3) * M^(1/3) ≤ j`. -/
theorem rpow_two_thirds_le_left {j M : ℝ} (hj : 0 < j) (hM : 0 < M) (hMj : M ≤ j) :
    j ^ ((2 : ℝ) / 3) * M ^ ((1 : ℝ) / 3) ≤ j := by
  apply le_of_pow_le_pow_left₀ (by decide : (3 : ℕ) ≠ 0) (by positivity)
  rw [(balance_identities hj hM).1]
  have : j ^ 3 = j ^ 2 * j := by ring
  rw [this]
  exact mul_le_mul_of_nonneg_left hMj (by positivity)

/-- `H_LZ` holds in full generality for the adaptive reveal environment `revealEnv`. -/
theorem H_LZ_revealEnv : H_LZ (ProgAdm revealEnv) := by
  intro p₀ hp₀
  by_cases hp1 : 1 < p₀
  · refine ⟨1, 1, one_pos, ?_⟩
    intro N M _ j T law _ _ _ hs
    have := succProb_le_one j law
    linarith
  · push Not at hp1
    refine ⟨min 1 (Real.sqrt (p₀ / 3)), ⌈2 / p₀⌉₊ + 1, lt_min one_pos (Real.sqrt_pos.2 (by positivity)), ?_⟩
    intro N M _ j T law hM0 hj hA hs
    have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
    have hMr : (0 : ℝ) < (M : ℝ) := card_fin_pos
    have hMgt : 2 / p₀ < (M : ℝ) := by
      have hceil : 2 / p₀ ≤ (⌈2 / p₀⌉₊ : ℝ) := Nat.le_ceil _
      have hM0' : (⌈2 / p₀⌉₊ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast hM0
      linarith
    have hinvM : 1 / (M : ℝ) < p₀ / 2 := by
      rw [div_lt_div_iff₀ hMr (by norm_num : (0 : ℝ) < 2), one_mul]
      have := (div_lt_iff₀ hp₀).1 hMgt
      linarith
    obtain ⟨hbd, hsmall⟩ := succProb_revealEnv_le hj hA
    by_contra hlt
    push Not at hlt
    set c : ℝ := min 1 (Real.sqrt (p₀ / 3))
    have hc1 : c ≤ 1 := min_le_left _ _
    have hcsq : c ^ 2 ≤ p₀ / 3 := by
      have hc0 : 0 ≤ c := le_min zero_le_one (Real.sqrt_nonneg _)
      have hcle : c ≤ Real.sqrt (p₀ / 3) := min_le_right _ _
      calc c ^ 2 ≤ (Real.sqrt (p₀ / 3)) ^ 2 := pow_le_pow_left₀ hc0 hcle 2
        _ = p₀ / 3 := Real.sq_sqrt (by positivity)
    by_cases hjM : (j : ℝ) ≤ (M : ℝ)
    · have hsq1 : (T : ℝ) ^ 2 < (c * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3))) ^ 2 :=
        pow_lt_pow_left₀ hlt (Nat.cast_nonneg T) (by norm_num)
      have hsq2 : (T : ℝ) ^ 2 < (p₀ / 3) * ((j : ℝ) * (M : ℝ)) := by
        calc (T : ℝ) ^ 2 < c ^ 2 * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
              rwa [mul_pow] at hsq1
          _ ≤ (p₀ / 3) * ((j : ℝ) * (M : ℝ)) :=
              mul_le_mul hcsq (rpow_two_thirds_sq_le hjr hMr hjM) (by positivity) (by positivity)
      have hbase : 3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ)) ≤ p₀ / 2 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (j : ℝ) * (M : ℝ))]
        nlinarith
      have hpow_le : (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j ≤ p₀ / 2 := by
        have hbase0 : 0 ≤ 3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ)) := by positivity
        have hp2 : p₀ / 2 ≤ 1 := by linarith
        calc (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j
            ≤ (p₀ / 2) ^ j := pow_le_pow_left₀ hbase0 hbase j
          _ = (p₀ / 2) ^ (j - 1) * (p₀ / 2) := by
              rw [← pow_succ, Nat.sub_add_cancel hj]
          _ ≤ 1 * (p₀ / 2) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by positivity) hp2) (by positivity)
          _ = p₀ / 2 := one_mul _
      linarith
    · push Not at hjM
      have hTlt : (T : ℝ) < (j : ℝ) := by
        calc (T : ℝ) < c * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) := hlt
          _ ≤ 1 * (j : ℝ) := mul_le_mul hc1 (rpow_two_thirds_le_left hjr hMr hjM.le) (by positivity) zero_le_one
          _ = (j : ℝ) := one_mul _
      have hT2j : T < 2 * j := by
        have : (T : ℝ) < (2 * j : ℕ) := by push_cast; linarith
        exact_mod_cast this
      have := hsmall hT2j
      linarith

/-- Explicit random-function collision lower bound (`[4, Theorem 12]`) for `ProgAdm revealEnv` with
constant `c₀ = 1 / 12`. -/
theorem LZ_revealEnv : LiuZhandry (ProgAdm revealEnv) (1 / 12) := by
  refine ⟨by norm_num, ?_⟩
  intro N M _ j T law hN hj hNM _ hA hs
  have hjr : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hMr : (0 : ℝ) < (M : ℝ) := card_fin_pos
  have hMbig : (100000 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hN.trans hNM
  have hinvM : 1 / (M : ℝ) ≤ 1 / 100000 := one_div_le_one_div_of_le (by norm_num) hMbig
  obtain ⟨hbd, hsmall⟩ := succProb_revealEnv_le hj hA
  by_contra hlt
  push Not at hlt
  by_cases hjM : (j : ℝ) ≤ (M : ℝ)
  · have hsq1 : (T : ℝ) ^ 2 < ((1 / 12 : ℝ) * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3))) ^ 2 :=
      pow_lt_pow_left₀ hlt (Nat.cast_nonneg T) (by norm_num)
    have hsq2 : (T : ℝ) ^ 2 < (1 / 144 : ℝ) * ((j : ℝ) * (M : ℝ)) := by
      calc (T : ℝ) ^ 2 < (1 / 12 : ℝ) ^ 2 * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by
            rwa [mul_pow] at hsq1
        _ ≤ (1 / 144 : ℝ) * ((j : ℝ) * (M : ℝ)) := by
            have := mul_le_mul_of_nonneg_left (rpow_two_thirds_sq_le hjr hMr hjM) (by norm_num : (0 : ℝ) ≤ 1 / 144)
            linarith
    have hbase : 3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ)) ≤ 1 / 96 := by
      rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (j : ℝ) * (M : ℝ))]
      nlinarith
    have hpow_le : (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j ≤ 1 / 96 := by
      calc (3 * (T : ℝ) ^ 2 / (2 * (j : ℝ) * (M : ℝ))) ^ j
          ≤ (1 / 96 : ℝ) ^ j := pow_le_pow_left₀ (by positivity) hbase j
        _ = (1 / 96 : ℝ) ^ (j - 1) * (1 / 96 : ℝ) := by
            rw [← pow_succ, Nat.sub_add_cancel hj]
        _ ≤ 1 * (1 / 96 : ℝ) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num)) (by norm_num)
        _ = 1 / 96 := one_mul _
    linarith
  · push Not at hjM
    have hTlt : (T : ℝ) < (j : ℝ) := by
      calc (T : ℝ) < (1 / 12 : ℝ) * ((j : ℝ) ^ ((2 : ℝ) / 3) * (M : ℝ) ^ ((1 : ℝ) / 3)) := hlt
        _ ≤ 1 * (j : ℝ) := mul_le_mul (by norm_num) (rpow_two_thirds_le_left hjr hMr hjM.le) (by positivity) zero_le_one
        _ = (j : ℝ) := one_mul _
    have hT2j : T < 2 * j := by
      have : (T : ℝ) < (2 * j : ℕ) := by push_cast; linarith
      exact_mod_cast this
    have := hsmall hT2j
    linarith

/-! ### Explicit programs in `ProgAdm revealEnv` -/

/-- The full-domain scan program lies in `ProgAdm revealEnv N M N` and outputs `U02C2.classes f`
with probability `1`. -/
theorem revealEnv_scan_alg (N M : ℕ) :
    ProgAdm revealEnv N M N (fun f : Fin N → Fin M => PMF.pure (U02C2.classes f)) ∧
    ∀ f : Fin N → Fin M, (2 : ℝ) / 3 ≤ ((PMF.pure (U02C2.classes f) : PMF (Out N)) (U02C2.classes f)).toReal := by
  refine ⟨⟨Prog.query (GQ.read Finset.univ) (fun T => Prog.pure (T.image Prod.snd)), ?_, ?_⟩, ?_⟩
  · refine CostLE.query (GQ.read Finset.univ) _ N ?_ fun _ => CostLE.pure _ _
    simp [revealEnv]
  · intro f
    rw [lawOut_revealEnv]
    simp only [evalDet, table_image_snd]
  · intro f
    simp [PMF.pure_apply]; norm_num

/-- A `2`-query program reading `{0, 1}` lies in `ProgAdm revealEnv N M 2` (for `2 ≤ N`),
witnessing that `ProgAdm revealEnv` admits sublinear-query algorithms excluded by `U02C2.fullModel`. -/
theorem revealEnv_sublinear_witness :
    ∃ law : (Fin 100 → Fin 100) → PMF (Out 100),
      ProgAdm revealEnv 100 100 2 law ∧ ¬ U02C2.fullModel 100 100 2 law := by
  let D : Finset (Fin 100) := {⟨0, by decide⟩, ⟨1, by decide⟩}
  let p : GProg (Fin 100) (Fin 100) (Out 100) :=
    Prog.query (GQ.read D) (fun T => Prog.pure (T.image Prod.snd))
  refine ⟨fun f => lawOut (revealEnv.ans 100 100 f) p, ⟨p, ?_, fun _ => rfl⟩, ?_⟩
  · refine CostLE.query (GQ.read D) _ 2 ?_ fun _ => CostLE.pure _ _
    have hD : D.card = 2 := Finset.card_pair (by decide : (⟨0, by decide⟩ : Fin 100) ≠ ⟨1, by decide⟩)
    simpa [revealEnv] using hD.le
  · intro h
    rcases h with ⟨h0, _⟩ | ⟨_, hle⟩
    · omega
    · omega

end U02C9
