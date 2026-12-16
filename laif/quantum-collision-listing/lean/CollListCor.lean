import CollListCorProb
import CollListCorUp
import CollListFix

/-!
# Corollary 2: the reduction from listing to the query lower bound

Let `f : Fin N → Fin m` be uniformly random with `m = ⌈N²/K⌉`. The module proves the following reduction of
Corollary 2. An algorithm that lists all classes of every function that satisfies the promise (every class has
two elements and `Σ_u C(c_u, 2) ≤ K`) correctly with probability at least `2/3` finds `demand K` pairwise
disjoint colliding pairs with probability at least `(2/3) (goodMass K μ V − loss)` on a random function, where
`μ = C(N,2)/m`, `V` is the variance of the number of colliding pairs and `loss` is the probability that three
points share a value (`CollListProb.good_prob`, from the first and second moments, Markov, Chebyshev and the
second-moment bound for one pair). With `56 K² ≤ N` the loss is at most `1/56`, so the algorithm attains a success
probability that exceeds `1/42` and the hypothesis `LiuZhandryModel` over the model of all such algorithms gives
`c/16 · N^(2/3) K^(1/3)` queries (`cor2_lower_alg`).

The model is `algModel`: an algorithm class assigns to each algorithm a number of queries and, for every
function, a law of its output (a set of classes); the success probability on `j` collisions is the average over
all functions of the probability that the output contains `j` pairwise disjoint colliding pairs. That the
cited lower bound holds in the model, in the regime `Reg`, is the hypothesis `LiuZhandryModel`.
-/

namespace CollListMain

open CollListProb Finset
open scoped ENNReal Classical

/-! ## Classes, the promise, found collisions -/

section Classes

variable {N m : ℕ}

/-- The set of points that have the same value as `x`. -/
def fiber (f : Fin N → Fin m) (x : Fin N) : Finset (Fin N) := univ.filter fun y => f y = f x

/-- The classes of `f`: the values with at least two preimages, each given by its set of preimages. -/
def classes (f : Fin N → Fin m) : Finset (Finset (Fin N)) :=
  (univ.image (fiber f)).filter fun S => 2 ≤ S.card

/-- The promise of Corollary 2: every class has two elements and `Σ_u C(c_u, 2) ≤ K`. -/
def Promise (K : ℕ) (f : Fin N → Fin m) : Prop :=
  (∀ x, (fiber f x).card ≤ 2) ∧ ∑ S ∈ classes f, S.card.choose 2 ≤ K

/-- `S` contains `j` pairwise disjoint pairs on which `f` is constant. -/
def Found (j : ℕ) (f : Fin N → Fin m) (S : Finset (Finset (Fin N))) : Prop :=
  ∃ J ⊆ S, J.card = j ∧ (∀ p ∈ J, p.card = 2 ∧ col f p) ∧ ∀ p ∈ J, ∀ q ∈ J, p ≠ q → Disjoint p q

theorem fiber_card_le (hT : ¬ Tr f) (x : Fin N) : (fiber f x).card ≤ 2 := by
  by_contra h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.1 (not_le.1 h)
  simp only [fiber, mem_filter, mem_univ, true_and] at ha hb hc
  exact hT ⟨a, b, c, hab, hbc, hac, ha.trans hb.symm, hb.trans hc.symm⟩

theorem classes_eq (hT : ¬ Tr f) : classes f = (prs N).filter (col f) := by
  classical
  ext S
  simp only [classes, prs, mem_filter, mem_image, mem_univ, true_and, mem_powersetCard,
    subset_univ]
  constructor
  · rintro ⟨⟨x, rfl⟩, h2⟩
    refine ⟨le_antisymm (fiber_card_le hT x) h2, ?_⟩
    intro y hy z hz
    simp only [fiber, mem_filter, mem_univ, true_and] at hy hz
    exact hy.trans hz.symm
  · rintro ⟨hc, hcol⟩
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 hc
    have hfa : fiber f a = {a, b} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        simp only [mem_insert, mem_singleton] at hy
        simp only [fiber, mem_filter, mem_univ, true_and]
        rcases hy with rfl | rfl
        · rfl
        · exact (hcol y (by simp) a (by simp))
      · rw [hc]; exact fiber_card_le hT a
    exact ⟨⟨a, hfa⟩, by rw [hc]⟩

theorem Good_promise {K : ℕ} (hG : Good (N := N) (M := m) K f) : Promise K f := by
  obtain ⟨hT, -, hle⟩ := hG
  refine ⟨fiber_card_le hT, ?_⟩
  rw [classes_eq hT]
  have : ∀ S ∈ (prs N).filter (col f), S.card.choose 2 = 1 := by
    intro S hS
    rw [(mem_powersetCard.1 (mem_filter.1 hS).1).2]; rfl
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
  exact hle

theorem Good_found {K : ℕ} (hG : Good (N := N) (M := m) K f) :
    Found (demand K) f (classes f) := by
  classical
  obtain ⟨hT, hdem, -⟩ := hG
  rw [classes_eq hT]
  have hc : demand K ≤ ((prs N).filter (col f)).card := hdem
  obtain ⟨J, hJsub, hJcard⟩ := Finset.exists_subset_card_eq hc
  refine ⟨J, hJsub, hJcard, fun p hp => ?_, fun p hp q hq hpq => ?_⟩
  · have := mem_filter.1 (hJsub hp)
    exact ⟨(mem_powersetCard.1 this.1).2, this.2⟩
  · have hp' := mem_filter.1 (hJsub hp)
    have hq' := mem_filter.1 (hJsub hq)
    exact disjoint_of_not_Tr hT hp'.1 hq'.1 hp'.2 hq'.2 hpq

end Classes

/-! ## Arithmetic of the random function -/

section Arith

/-- With `m = ⌈N²/K⌉` and `4 K ≤ N`, the mean `C(N,2)/m` of the number of colliding pairs lies in
`[K/4, K/2]`. -/
theorem mu_range {N m K : ℕ} (hK : 1 ≤ K) (hNK : 4 * K ≤ N)
    (hm1 : (N:ℝ)^2 / K ≤ m) (hm2 : (m:ℝ) < (N:ℝ)^2 / K + 1) :
    (K:ℝ) / 4 ≤ pc N / m ∧ pc N / m ≤ (K:ℝ) / 2 := by
  have hK0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hN4 : (4:ℝ) * K ≤ N := by exact_mod_cast hNK
  have hN : (4:ℝ) ≤ N := by linarith
  have hKm : (N:ℝ)^2 ≤ m * K := by
    have := (div_le_iff₀ (by linarith : (0:ℝ) < K)).1 hm1
    linarith
  have hKm2 : (m:ℝ) * K < N^2 + K := by
    have := (lt_div_iff₀ (by linarith : (0:ℝ) < K)).mp (by linarith : (m:ℝ) - 1 < (N:ℝ)^2 / K)
    nlinarith [(div_mul_cancel₀ ((N:ℝ)^2) (by linarith : (K:ℝ) ≠ 0))]
  have hm0 : (0:ℝ) < m := by
    have : (0:ℝ) < (N:ℝ)^2 / K := by positivity
    linarith
  have hpc : pc N = (N:ℝ) * (N - 1) / 2 := by
    unfold pc; rw [Nat.cast_choose_two]
  rw [hpc]
  constructor
  · rw [div_div, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · rw [div_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith

/-- The loss from three equal values: at most `1/56` when `56 K² ≤ N` and `m ≥ N²/K`. -/
theorem loss_le {N m K : ℕ} (hK : 1 ≤ K) (hNK : 56 * K^2 ≤ N) (hm1 : (N:ℝ)^2 / K ≤ m) :
    (N:ℝ)^3 / (m:ℝ)^2 ≤ 1 / 56 := by
  have hK0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hN : (56:ℝ) * K^2 ≤ N := by exact_mod_cast hNK
  have hN0 : (0:ℝ) < N := by nlinarith
  have hKm : (N:ℝ)^2 ≤ m * K := by
    have := (div_le_iff₀ (by linarith : (0:ℝ) < K)).1 hm1
    linarith
  have hm0 : (0:ℝ) < m := by
    have : (0:ℝ) < (N:ℝ)^2 / K := by positivity
    linarith
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have h2 : (N:ℝ)^4 ≤ (m:ℝ)^2 * K^2 := by
    have := pow_le_pow_left₀ (by positivity) hKm 2
    nlinarith
  have h3 : (56:ℝ) * N^3 * K^2 ≤ (m:ℝ)^2 * K^2 := by nlinarith [pow_pos hN0 3]
  have hK2 : (0:ℝ) < K^2 := by positivity
  nlinarith [le_of_mul_le_mul_right h3 hK2]

end Arith

/-! ## The query model of listing algorithms -/

section Model

/-- A class of algorithms on functions `Fin N → Fin m`: for each range size `m`, a type of algorithms; each
algorithm has a number of queries and, for every function, a law of its output (a set of classes). -/
structure AlgClass (N : ℕ) where
  Alg : ℕ → Type
  out : {m : ℕ} → Alg m → (Fin N → Fin m) → PMF (Finset (Finset (Fin N)))
  queries : {m : ℕ} → Alg m → ℕ

theorem pmf_le_one {α : Type} (p : PMF α) (s : Set α) : p.toOuterMeasure s ≤ 1 :=
  calc p.toOuterMeasure s ≤ p.toOuterMeasure Set.univ := PMF.toOuterMeasure_mono p (by simp)
    _ = 1 := (PMF.toOuterMeasure_apply_eq_one_iff _ _).2 (Set.subset_univ _)

namespace AlgClass

variable {N : ℕ} (Cl : AlgClass N)

/-- Probability that the output of `A` on `f` lies in `E`. -/
noncomputable def probOut {m : ℕ} (A : Cl.Alg m) (f : Fin N → Fin m)
    (E : Set (Finset (Finset (Fin N)))) : ℝ :=
  ((Cl.out A f).toOuterMeasure E).toReal

theorem probOut_nonneg {m : ℕ} (A : Cl.Alg m) (f : Fin N → Fin m) (E) : 0 ≤ Cl.probOut A f E :=
  ENNReal.toReal_nonneg

theorem probOut_mono {m : ℕ} (A : Cl.Alg m) (f : Fin N → Fin m) {E E' : Set (Finset (Finset (Fin N)))}
    (h : E ⊆ E') : Cl.probOut A f E ≤ Cl.probOut A f E' :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_le_one _ _))
    (PMF.toOuterMeasure_mono _ (fun x hx => h hx.1))

/-- Success probability of `A` for `j` disjoint collisions of a uniformly random function: the average, over
all functions, of the probability that the output contains `j` pairwise disjoint colliding pairs. -/
noncomputable def succ {m : ℕ} (A : Cl.Alg m) (j : ℕ) : ℝ :=
  ev (fun f : Fin N → Fin m => Cl.probOut A f {S | Found j f S})

/-- `A` lists all classes of every function with the promise `Promise K`, correctly with probability at least
`2/3`. -/
def Lists {m : ℕ} (A : Cl.Alg m) (K : ℕ) : Prop :=
  ∀ f : Fin N → Fin m, Promise K f → 2/3 ≤ Cl.probOut A f {classes f}

end AlgClass

/-- The query model over an algorithm class: the pairs (success probability, number of queries) that the
algorithms attain for `j` disjoint collisions of a random function with range size `M`, in the regime `Reg`. -/
noncomputable def algModel {N : ℕ} (Cl : AlgClass N) (Reg : ℕ → ℝ → Prop) : CollModel where
  Ach j M := {pq | ∃ (m : ℕ) (A : Cl.Alg m), (m:ℝ) = M ∧ pq.1 = Cl.succ A j ∧ pq.2 = Cl.queries A}
  Reg := Reg

/-- Corollary 2, lower bound: every algorithm that lists the classes of all functions with two-element classes
and at most `K` colliding pairs, correctly with probability at least `2/3`, makes at least
`c/16 · N^(2/3) K^(1/3)` queries, given the bound of [4, Theorem 12] in the model of such algorithms
(`LiuZhandryModel`) in a regime that contains `(demand K, ⌈N²/K⌉)`, for `1 ≤ K` and `56 K² ≤ N`. -/
theorem cor2_lower_alg {N K m : ℕ} (Cl : AlgClass N) (Reg : ℕ → ℝ → Prop) {c : ℝ}
    (hLZ : LiuZhandryModel (algModel Cl Reg) c) (hK : 1 ≤ K) (hNK : 56 * K^2 ≤ N)
    (hmdef : m = ⌈(N:ℝ)^2 / K⌉₊) (A : Cl.Alg m) (hreg : Reg (demand K) (m : ℕ))
    (hlist : Cl.Lists A K) :
    c / 16 * ((N:ℝ) ^ ((2:ℝ)/3) * (K:ℝ) ^ ((1:ℝ)/3)) ≤ Cl.queries A := by
  have hK0 : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hN0 : 0 < N := by nlinarith
  have hm1 : (N:ℝ)^2 / K ≤ m := hmdef ▸ Nat.le_ceil _
  have hm2 : (m:ℝ) < (N:ℝ)^2 / K + 1 := hmdef ▸ Nat.ceil_lt_add_one (by positivity)
  have hm0 : 0 < m := by
    have : (0:ℝ) < (N:ℝ)^2 / K := by positivity
    exact_mod_cast (by linarith : (0:ℝ) < m)
  have hmu := mu_range (N := N) (m := m) hK (by nlinarith) hm1 hm2
  have hKm : (N:ℝ)^2 ≤ m * K := by
    have := (div_le_iff₀ (by linarith : (0:ℝ) < K)).1 hm1
    linarith
  have hloss : pr (Tr (N := N) (M := m)) ≤ 1/56 :=
    (pr_Tr_le hm0).trans (loss_le hK hNK hm1)
  have hgood := good_prob (N := N) hm0 hK hmu.1 hmu.2
  -- the success probability on a random function
  have hsucc : 2/3 * pr (Good (N := N) (M := m) K) ≤ Cl.succ A (demand K) := by
    classical
    rw [pr_def, ← ev_mul_left]
    refine ev_mono fun f => ?_
    by_cases hG : Good K f
    · rw [if_pos hG, mul_one]
      exact (hlist f (Good_promise hG)).trans
        (Cl.probOut_mono A f (fun S hS => by
          simp only [Set.mem_singleton_iff] at hS
          subst hS; exact Good_found hG))
    · rw [if_neg hG, mul_zero]; exact Cl.probOut_nonneg A f _
  have hach : (Cl.succ A (demand K), (Cl.queries A : ℝ)) ∈ (algModel Cl Reg).Ach (demand K) (m:ℝ) :=
    ⟨m, A, rfl, rfl, rfl⟩
  have hV := Vr_le (N := N) hm0
  exact cor2_lower_model (Mo := algModel Cl Reg) (N := (N:ℝ)) (M := (m:ℝ)) (μ := pc N / m)
    (V := Vr N m) (loss := pr (Tr (N := N) (M := m))) (p := Cl.succ A (demand K)) (K := K)
    (by exact_mod_cast hN0) (by exact_mod_cast hm0) hK (by
      have := (div_le_iff₀ (by linarith : (0:ℝ) < K)).1 hm1
      linarith) hmu.1 hmu.2 hV Vr_nonneg hloss (by linarith) hLZ hreg hach

end Model

/-! ## Non-vacuity -/

/-- Under the size conditions of `cor2_lower_alg` some function is good: no three points share a value, and
it has between `demand K` and `K` colliding pairs. -/
theorem exists_good {N K m : ℕ} (hK : 1 ≤ K) (hNK : 56 * K^2 ≤ N) (hm0 : 0 < m)
    (hm1 : (N:ℝ)^2 / K ≤ m) (hm2 : (m:ℝ) < (N:ℝ)^2 / K + 1) : ∃ f : Fin N → Fin m, Good K f := by
  classical
  have hmu := mu_range (N := N) (m := m) hK (by nlinarith) hm1 hm2
  have hloss : pr (Tr (N := N) (M := m)) ≤ 1/56 := (pr_Tr_le hm0).trans (loss_le hK hNK hm1)
  have hgood := good_prob (N := N) hm0 hK hmu.1 hmu.2
  have hp := cor2_prob hK hmu.1 hmu.2 (Vr_le hm0) Vr_nonneg hloss
  by_contra hcon
  push_neg at hcon
  have : pr (Good (N := N) (M := m) K) = 0 := by
    rw [pr_def, ev_congr (h := fun _ => (0:ℝ)) (fun f => by simp [hcon f])]
    simp [ev]
  linarith

section Content

/-- An algorithm class with one algorithm per range size, `q` queries and the output law `law`. -/
def constClass (N q : ℕ) (law : (m : ℕ) → (Fin N → Fin m) → PMF (Finset (Finset (Fin N)))) :
    AlgClass N where
  Alg _ := Unit
  out := fun {m} _ f => law m f
  queries _ := q

/-- Algorithms that read the whole input (`N` queries) and output the classes. -/
noncomputable def fullClass (N : ℕ) : AlgClass N := constClass N N fun _ f => PMF.pure (classes f)

/-- The regime of the instance: `j^(2/3) M^(1/3) ≤ N`. -/
def regFull (N : ℕ) (j : ℕ) (M : ℝ) : Prop := (j:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3) ≤ N

theorem probOut_pure_classes {N m q : ℕ} (A : (constClass N q fun _ f => PMF.pure (classes f)).Alg m)
    (f : Fin N → Fin m) :
    (constClass N q fun _ f => PMF.pure (classes f)).probOut A f {classes f} = 1 := by
  simp [AlgClass.probOut, constClass, PMF.toOuterMeasure_pure_apply]

theorem probOut_pure_const {N m q : ℕ} (a : Finset (Finset (Fin N)))
    (A : (constClass N q fun _ _ => PMF.pure a).Alg m) (f : Fin N → Fin m)
    (E : Set (Finset (Finset (Fin N)))) :
    (constClass N q fun _ _ => PMF.pure a).probOut A f E = if a ∈ E then 1 else 0 := by
  unfold AlgClass.probOut
  simp only [constClass]
  rw [PMF.toOuterMeasure_pure_apply]
  split_ifs <;> simp

/-- The cited lower bound holds in the model of the algorithms that read the whole input. -/
theorem fullClass_LZ (N : ℕ) : LiuZhandryModel (algModel (fullClass N) (regFull N)) 1 := by
  refine ⟨one_pos, ?_⟩
  rintro j M hreg p q ⟨m, A, -, -, rfl⟩ -
  have hreg' : (j:ℝ) ^ ((2:ℝ)/3) * M ^ ((1:ℝ)/3) ≤ N := hreg
  simpa [fullClass, constClass, one_mul] using hreg'

/-- The hypotheses of `cor2_lower_alg` hold together: `N = 64`, `K = 1`, `m = 4096`, the algorithm that reads
the whole input, and the conclusion holds. -/
theorem cor2_lower_alg_content :
    ∃ (Cl : AlgClass 64) (Reg : ℕ → ℝ → Prop) (c : ℝ), 0 < c ∧ LiuZhandryModel (algModel Cl Reg) c ∧
      ∃ A : Cl.Alg 4096, Reg (demand 1) (4096 : ℕ) ∧ Cl.Lists A 1 ∧
        c / 16 * (((64:ℕ):ℝ) ^ ((2:ℝ)/3) * ((1:ℕ):ℝ) ^ ((1:ℝ)/3)) ≤ Cl.queries A := by
  have hd : demand 1 = 1 := by norm_num [demand]
  have hm : (4096 : ℕ) = ⌈((64:ℕ):ℝ)^2 / ((1:ℕ):ℝ)⌉₊ := by
    have : ((64:ℕ):ℝ)^2 / ((1:ℕ):ℝ) = ((4096:ℕ):ℝ) := by norm_num
    rw [this, Nat.ceil_natCast]
  have hreg : regFull 64 (demand 1) (4096 : ℕ) := by
    rw [hd]
    unfold regFull
    have h1 : ((4096:ℕ):ℝ) ^ ((1:ℝ)/3) ≤ 64 := by
      calc ((4096:ℕ):ℝ) ^ ((1:ℝ)/3) ≤ ((64:ℝ)^3) ^ ((1:ℝ)/3) :=
            Real.rpow_le_rpow (by positivity) (by norm_num) (by norm_num)
        _ = 64 := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    simpa using h1
  have hlist : (fullClass 64).Lists (m := 4096) () 1 := by
    intro f _
    rw [show (fullClass 64).probOut () f {classes f} = 1 from probOut_pure_classes _ f]
    norm_num
  refine ⟨fullClass 64, regFull 64, 1, one_pos, fullClass_LZ 64, (), hreg, hlist, ?_⟩
  have := cor2_lower_alg (K := 1) (N := 64) (m := 4096) (fullClass 64) (regFull 64) (fullClass_LZ 64)
    le_rfl (by norm_num) hm () hreg hlist
  simpa using this

/-- Without the cited lower bound the conclusion fails: algorithms that list with no queries exist in an
abstract class, and then `c/16 · N^(2/3) K^(1/3) > 0` exceeds the number of queries. -/
theorem cor2_lower_alg_needs_LZ {c : ℝ} (hc : 0 < c) :
    ∃ (Cl : AlgClass 64) (A : Cl.Alg 4096), Cl.Lists A 1 ∧
      ¬ c / 16 * (((64:ℕ):ℝ) ^ ((2:ℝ)/3) * ((1:ℕ):ℝ) ^ ((1:ℝ)/3)) ≤ Cl.queries A := by
  refine ⟨constClass 64 0 fun _ f => PMF.pure (classes f), (), ?_, ?_⟩
  · intro f _
    rw [show (constClass 64 0 fun _ f => PMF.pure (classes f)).probOut () f {classes f} = 1 from
      probOut_pure_classes (q := 0) (m := 4096) () f]
    norm_num
  · simp only [constClass, Nat.cast_zero, not_le]
    have : (0:ℝ) < ((64:ℕ):ℝ) ^ ((2:ℝ)/3) := by positivity
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    positivity

/-- Without listing the conclusion fails: the algorithm that makes no query and outputs nothing does not
list, while the cited bound holds (with `c = 1`) in the model of such algorithms. -/
theorem cor2_lower_alg_needs_listing :
    ∃ (Cl : AlgClass 64) (Reg : ℕ → ℝ → Prop) (A : Cl.Alg 4096),
      LiuZhandryModel (algModel Cl Reg) 1 ∧ ¬ Cl.Lists A 1 ∧
      ¬ (1:ℝ) / 16 * (((64:ℕ):ℝ) ^ ((2:ℝ)/3) * ((1:ℕ):ℝ) ^ ((1:ℝ)/3)) ≤ Cl.queries A := by
  let Cl : AlgClass 64 := constClass 64 0 fun _ _ => PMF.pure ∅
  refine ⟨Cl, fun _ _ => True, (), ?_, ?_, ?_⟩
  · refine ⟨one_pos, ?_⟩
    rintro j M - p q ⟨m, A, -, hp, hq⟩ h42
    have hq0 : q = 0 := by simpa [Cl, constClass] using hq
    rw [hq0]
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · exfalso
      have hs : Cl.succ A j = 0 := by
        unfold AlgClass.succ
        have hz : ∀ f : Fin 64 → Fin m, Cl.probOut A f {S | Found j f S} = 0 := by
          intro f
          have hnot : (∅ : Finset (Finset (Fin 64))) ∉ {S | Found j f S} := by
            rintro ⟨J, hJ, hc, -⟩
            have : J = ∅ := Finset.subset_empty.1 hJ
            subst this
            simp at hc
            omega
          have key := probOut_pure_const (N := 64) (m := m) (q := 0) ∅ A f {S | Found j f S}
          rw [if_neg hnot] at key
          exact key
        rw [ev_congr (h := fun _ => (0:ℝ)) hz]
        simp [ev]
      simp only at hp
      rw [hs] at hp
      linarith
  · intro h
    obtain ⟨f, hf⟩ := exists_good (N := 64) (K := 1) (m := 4096) le_rfl (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    have h1 := h f (Good_promise hf)
    have hne : (∅ : Finset (Finset (Fin 64))) ∉ ({classes f} : Set (Finset (Finset (Fin 64)))) := by
      intro hmem
      obtain ⟨J, hJ, hc, -⟩ := Good_found hf
      have h0 : classes f = ∅ := (Set.mem_singleton_iff.1 hmem).symm
      rw [h0] at hJ
      have : J = ∅ := Finset.subset_empty.1 hJ
      subst this
      have hd : demand 1 = 1 := by norm_num [demand]
      rw [hd] at hc
      simp at hc
    have key := probOut_pure_const (N := 64) (m := 4096) (q := 0) ∅ () f {classes f}
    rw [if_neg hne] at key
    have h2 : (2:ℝ)/3 ≤ 0 := key ▸ h1
    norm_num at h2
  · simp only [Cl, constClass, Nat.cast_zero, not_le]
    have : (0:ℝ) < ((64:ℕ):ℝ) ^ ((2:ℝ)/3) := by positivity
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    positivity

end Content

section UpContent

/-- The hypotheses of `cor2_listing_cost` hold together: `N = 2^20`, `K = 1`, one stage, free set-up and walk
programs; the conclusion holds. -/
theorem cor2_listing_cost_content :
    let ans : (q : Unit) → PMF Unit := fun _ => PMF.pure ()
    let cost : Unit → ℕ := fun _ => 1
    let prog : ℕ → Unit → QueryModel.Prog Unit (fun _ => Unit) Unit := fun _ y => QueryModel.Prog.pure y
    (12:ℝ) ≤ 2^20 ∧ (1:ℝ) ≤ 1 ∧ (1:ℝ) ≤ ((2:ℝ)^20) ^ ((2:ℝ)/5) ∧
      RadixCost ans cost prog (2^20) 1 0 ∧
      QueryModel.Prog.expCost ans cost ((chain (fun i y => (prog i y).bind (prog i)) () (0+1)).bind
        (fun y => chain (fun _ z => (QueryModel.Prog.pure z : QueryModel.Prog Unit (fun _ => Unit) Unit)) y 0))
        ≤ ENNReal.ofReal (4 * (56 * 96000 * (5*1)) * (((2:ℝ)^20) ^ ((2:ℝ)/3) * (1:ℝ) ^ ((1:ℝ)/3))) := by
  intro ans cost prog
  refine ⟨by norm_num, le_rfl, Real.one_le_rpow (by norm_num) (by norm_num), ?_, ?_⟩
  · intro i _ x
    simp only [prog, QueryModel.Prog.expCost_pure]
    exact bot_le
  · refine cor2_listing_cost ans cost prog prog () (2^20) 1 1 (by norm_num) le_rfl
      (Real.one_le_rpow (by norm_num) (by norm_num)) (by norm_num) 0 0 (fun _ => 0)
      (by rw [pow_zero]; exact Real.one_lt_rpow (by norm_num) (by norm_num)) (fun i hi => absurd hi (by omega))
      (fun i _ => by simp) ?_ ?_
    · intro i _ x
      simp only [prog, QueryModel.Prog.expCost_pure]
      exact bot_le
    · intro i _ y
      simp only [prog, QueryModel.Prog.expCost_pure]
      exact bot_le

/-- The range `K ≤ N^(2/5)` is needed: for `N = 2` and `K = 2^12` the two stage terms exceed
`4 N^(2/3) K^(1/3)`. -/
theorem cor2_stage_sum_needs_range :
    ∃ N K : ℝ, 1 ≤ N ∧ 1 ≤ K ∧ N ^ ((2:ℝ)/5) < K ∧
      ¬ (N ^ ((2:ℝ)/3) * (K+1) ^ ((1:ℝ)/3) + Real.sqrt N * (K+1) ^ ((3:ℝ)/4) ≤
        4 * (N ^ ((2:ℝ)/3) * K ^ ((1:ℝ)/3))) := by
  have hK34 : ((2:ℝ)^(12:ℕ)) ^ ((3:ℝ)/4) = 2^9 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have hK13 : ((2:ℝ)^(12:ℕ)) ^ ((1:ℝ)/3) = 2^4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  have h23 : (2:ℝ) ^ ((2:ℝ)/3) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2:ℝ)/3 ≤ 1)
  have h25 : (2:ℝ) ^ ((2:ℝ)/5) ≤ 2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (2:ℝ)/5 ≤ 1)
  refine ⟨2, (2:ℝ)^(12:ℕ), by norm_num, by norm_num, by linarith [show (2:ℝ) < 2^12 by norm_num], ?_⟩
  intro h
  have h1 : ((2:ℝ)^(12:ℕ)) ^ ((3:ℝ)/4) ≤ ((2:ℝ)^(12:ℕ) + 1) ^ ((3:ℝ)/4) :=
    Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
  have hs : (1:ℝ) ≤ Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have h0 : 0 ≤ (2:ℝ) ^ ((2:ℝ)/3) * ((2:ℝ)^(12:ℕ) + 1) ^ ((1:ℝ)/3) := by positivity
  rw [hK34] at h1
  rw [hK13] at h
  have h2 : (2:ℝ)^9 ≤ Real.sqrt 2 * ((2:ℝ)^(12:ℕ) + 1) ^ ((3:ℝ)/4) := by
    nlinarith [show (0:ℝ) ≤ ((2:ℝ)^(12:ℕ) + 1) ^ ((3:ℝ)/4) by positivity]
  have h3 : 4 * ((2:ℝ) ^ ((2:ℝ)/3) * 2^4) ≤ 128 := by nlinarith
  norm_num at h2 h3 h
  linarith

end UpContent

end CollListMain
