import Mathlib

/-!
# Distance of a classical tree state from TTNS(G, r)

A tree `G` is given by its edges `k : K`, each with two distinct ends `e1 k`, `e2 k` among the
vertices `V`, and by cut data: for every edge `k` a set `side k` of vertices that contains exactly
one end of `k` and, for every other edge, both of its ends or none. This is what removing an edge
of a tree gives. Every edge carries a letter of a finite alphabet `A`, and vertex `v` carries the
letters of its incident edges `δ v`, so a configuration is `z : ∀ v, δ v → A` and a state is a real
vector indexed by configurations. Amplitudes are real, since all states considered here are real.

* `mat k φ`: the matricization of `φ` at the cut of edge `k`, rows indexed by the configurations of
  the vertices in `side k`, columns by the configurations of the others.
* `TTNS A r`: the states whose cut matricization has rank at most `r` at every edge. On a tree this
  is the set of tree tensor network states of bond dimension at most `r`, a classical fact; here it
  is the definition.
* `state p`: the classical tree state `ψ_p = ∑_x √p(x) |x_δ(v)⟩_v` of a law `p` on the edge
  letters, and `condState p S` the same sum restricted to the `x` with `x k ∈ S k` for every `k`.
* `Far r ε ψ`: every unit vector of `TTNS A r` has squared overlap at most `1 - ε²` with `ψ`.
  Allowing real vectors only, this is implied by the same statement for complex vectors.

Main results, for a law `p x = c ∏_v φ_v(x_δ(v))` with `c ≥ 0`, `φ_v ≥ 0` (site-factor form):

* `cond_mem_ttns`: if every `S k` has at most `r` letters, then `condState p S ∈ TTNS A r`. At edge
  `k` the matricization is a sum over the letters `d ∈ S k` of rank one matrices, since given the
  letter of `k` the remaining factors split between the two sides of the cut.
* `overlap_cond`: `⟨ψ_S, ψ_p⟩ = ‖ψ_S‖² = Pr_p[x k ∈ S k for all k]`.
* `far_imp_U`: if `∑ p = 1`, `r ≥ 1` and `ψ_p` is `ε`-far from `TTNS A r`, then for every choice of
  sets `S k` of at most `r` letters, `ε² ≤ Pr_p[x k ∉ S k for some k]`.

Content: `ex` is a tree with one edge and two vertices, `exP` the uniform law on two letters with
its site-factor form (`ex_law`, `ex_sum`), and `ex_not_mem` shows that its classical tree state has
cut rank two, so it is not in `TTNS (Fin 2) 1`.
-/

namespace TTNSTest

open Finset

noncomputable section

/-- A tree on the vertices `V` with edges `K`, given by the two ends of every edge and, for every
edge `k`, the vertex set `side k` of one component after removing `k`: it contains exactly one end
of `k`, and every other edge has both ends in it or both ends outside. -/
structure CutTree (V K : Type*) where
  e1 : K → V
  e2 : K → V
  ne : ∀ k, e1 k ≠ e2 k
  side : K → Finset V
  cross : ∀ k, (e1 k ∈ side k ↔ e2 k ∉ side k)
  sep : ∀ k j, j ≠ k → (e1 j ∈ side k ↔ e2 j ∈ side k)

/-- Real inner product `∑_z φ(z) ψ(z)`. -/
def ip {Ω : Type*} [Fintype Ω] (φ ψ : Ω → ℝ) : ℝ := ∑ z, φ z * ψ z

/-- Squared norm `∑_z φ(z)²`. -/
def nrm2 {Ω : Type*} [Fintype Ω] (φ : Ω → ℝ) : ℝ := ∑ z, φ z ^ 2

/-- `Pr_p[x k ∈ S k for all k]`. -/
def probIn {K A : Type*} [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]
    (p : (K → A) → ℝ) (S : K → Finset A) : ℝ :=
  ∑ x, if ∀ k, x k ∈ S k then p x else 0

/-- A function of a row and a column index that is a product `u a * w b`. -/
def IsProd {R C : Type*} (F : R → C → ℝ) : Prop :=
  ∃ u : R → ℝ, ∃ w : C → ℝ, ∀ a b, F a b = u a * w b

section IsProd

variable {R C : Type*}

theorem isProd_const (t : ℝ) : IsProd (fun (_ : R) (_ : C) => t) :=
  ⟨fun _ => t, fun _ => 1, fun _ _ => (mul_one t).symm⟩

theorem IsProd.mul {F G : R → C → ℝ} (hF : IsProd F) (hG : IsProd G) :
    IsProd (fun a b => F a b * G a b) := by
  obtain ⟨u, w, h⟩ := hF
  obtain ⟨u', w', h'⟩ := hG
  exact ⟨fun a => u a * u' a, fun b => w b * w' b, fun a b => by simp only [h, h']; ring⟩

theorem isProd_prod {ι : Type*} (s : Finset ι) (F : ι → R → C → ℝ)
    (h : ∀ i ∈ s, IsProd (F i)) : IsProd (fun a b => ∏ i ∈ s, F i a b) := by
  obtain ⟨u, w, huw⟩ := Finset.prod_induction F (fun G : R → C → ℝ => IsProd G)
    (fun G H hG hH => hG.mul hH) (isProd_const 1) h
  refine ⟨u, w, fun a b => ?_⟩
  rw [← huw a b]
  simp only [Finset.prod_apply]

theorem isProd_of_row {F : R → C → ℝ} (h : ∀ a b b', F a b = F a b') : IsProd F := by
  rcases isEmpty_or_nonempty C with hC | ⟨⟨b0⟩⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun _ b => (hC.false b).elim⟩
  · exact ⟨fun a => F a b0, fun _ => 1, fun a b => by rw [mul_one, h a b b0]⟩

theorem isProd_of_col {F : R → C → ℝ} (h : ∀ a a' b, F a b = F a' b) : IsProd F := by
  rcases isEmpty_or_nonempty R with hR | ⟨⟨a0⟩⟩
  · exact ⟨fun _ => 0, fun _ => 0, fun a _ => (hR.false a).elim⟩
  · exact ⟨fun _ => 1, fun b => F a0 b, fun a b => by rw [one_mul, h a a0 b]⟩

end IsProd

/-- `[a1 = a2 ∈ s] = ∑_{d ∈ s} [a1 = d][a2 = d]`. -/
theorem ind_sum {A : Type*} [DecidableEq A] (s : Finset A) (a1 a2 : A) :
    (if a1 = a2 ∧ a1 ∈ s then (1 : ℝ) else 0) =
      ∑ d ∈ s, (if a1 = d then (1 : ℝ) else 0) * (if a2 = d then 1 else 0) := by
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq]
  by_cases h1 : a1 ∈ s
  · rcases eq_or_ne a1 a2 with rfl | h2
    · simp [h1]
    · simp [h1, h2, h2.symm]
  · simp [h1]

namespace CutTree

variable {V K A : Type*} (T : CutTree V K)

/-- The edges incident to `v`. -/
abbrev δ (v : V) := {j : K // T.e1 j = v ∨ T.e2 j = v}

variable (A) in
/-- Configurations: every vertex carries the letters of its incident edges. -/
abbrev Conf := ∀ v, T.δ v → A

variable (A) in
/-- Configurations of the vertices in `side k`. -/
abbrev Row (k : K) := ∀ v : {v // v ∈ T.side k}, T.δ v.1 → A

variable (A) in
/-- Configurations of the vertices outside `side k`. -/
abbrev Col (k : K) := ∀ v : {v // v ∉ T.side k}, T.δ v.1 → A

variable [Fintype V] [DecidableEq V] [Fintype K] [DecidableEq K] [Fintype A] [DecidableEq A]

/-- The configuration of a global letter assignment `x`. -/
def loc (x : K → A) : T.Conf A := fun _ j => x j.1

/-- The letters read at the first end of every edge. -/
def glob (z : T.Conf A) : K → A := fun j => z (T.e1 j) ⟨j, Or.inl rfl⟩

/-- The two ends of every edge carry the same letter. -/
def Consistent (z : T.Conf A) : Prop :=
  ∀ j, z (T.e1 j) ⟨j, Or.inl rfl⟩ = z (T.e2 j) ⟨j, Or.inr rfl⟩

theorem glob_loc (x : K → A) : T.glob (T.loc x) = x := rfl

theorem consistent_loc (x : K → A) : T.Consistent (T.loc x) := fun _ => rfl

theorem loc_glob {z : T.Conf A} (hz : T.Consistent z) : T.loc (T.glob z) = z := by
  funext v j
  obtain ⟨j, hj⟩ := j
  show z (T.e1 j) ⟨j, Or.inl rfl⟩ = z v ⟨j, hj⟩
  rcases hj with h | h
  · subst h; rfl
  · subst h; exact hz j

theorem sum_loc_of_consistent (F : (K → A) → ℝ) {z : T.Conf A} (hz : T.Consistent z) :
    (∑ x, if T.loc x = z then F x else 0) = F (T.glob z) := by
  rw [Finset.sum_eq_single (T.glob z)]
  · rw [if_pos (T.loc_glob hz)]
  · intro x _ hx
    rw [if_neg]
    rintro rfl
    exact hx (T.glob_loc x).symm
  · intro h
    exact absurd (mem_univ _) h

theorem sum_loc_of_not_consistent (F : (K → A) → ℝ) {z : T.Conf A} (hz : ¬ T.Consistent z) :
    (∑ x, if T.loc x = z then F x else 0) = 0 := by
  apply Finset.sum_eq_zero
  intro x _
  rw [if_neg]
  rintro rfl
  exact hz (T.consistent_loc x)

/-- The vector `∑_x w(x) |loc x⟩`. -/
def amp (w : (K → A) → ℝ) (z : T.Conf A) : ℝ := ∑ x, if T.loc x = z then w x else 0

theorem amp_loc (w : (K → A) → ℝ) (x : K → A) : T.amp w (T.loc x) = w x := by
  rw [amp, T.sum_loc_of_consistent w (T.consistent_loc x), glob_loc]

theorem sum_amp_mul (w : (K → A) → ℝ) (g : T.Conf A → ℝ) :
    ∑ z, T.amp w z * g z = ∑ x, w x * g (T.loc x) := by
  simp only [amp, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- The classical tree state `ψ_p = ∑_x √p(x) |loc x⟩`. -/
def state (p : (K → A) → ℝ) (z : T.Conf A) : ℝ := T.amp (fun x => √(p x)) z

/-- The conditioned state `∑_x √p(x) [x k ∈ S k for all k] |loc x⟩` (not normalized). -/
def condState (p : (K → A) → ℝ) (S : K → Finset A) (z : T.Conf A) : ℝ :=
  T.amp (fun x => if ∀ k, x k ∈ S k then √(p x) else 0) z

/-- Gluing a row and a column configuration of the cut at `k`. -/
def merge {k : K} (a : T.Row A k) (b : T.Col A k) : T.Conf A :=
  fun v => if h : v ∈ T.side k then a ⟨v, h⟩ else b ⟨v, h⟩

/-- The matricization of `φ` at the cut of edge `k`. -/
def mat (k : K) (φ : T.Conf A → ℝ) : Matrix (T.Row A k) (T.Col A k) ℝ :=
  Matrix.of fun a b => φ (T.merge a b)

variable (A) in
/-- States whose cut matricization has rank at most `r` at every edge. -/
def TTNS (r : ℕ) : Set (T.Conf A → ℝ) := {φ | ∀ k, (T.mat k φ).rank ≤ r}

/-- `ψ` is `ε`-far from `TTNS A r`: every unit vector of `TTNS A r` has squared overlap at most
`1 - ε²` with `ψ`. -/
def Far (r : ℕ) (ε : ℝ) (ψ : T.Conf A → ℝ) : Prop :=
  ∀ φ ∈ T.TTNS A r, nrm2 φ = 1 → ip φ ψ ^ 2 ≤ 1 - ε ^ 2

/-- Indicator that edge `j` carries the same letter at both ends and that this letter lies in
`S j`. -/
def E (S : K → Finset A) (j : K) (z : T.Conf A) : ℝ :=
  if z (T.e1 j) ⟨j, Or.inl rfl⟩ = z (T.e2 j) ⟨j, Or.inr rfl⟩ ∧ z (T.e1 j) ⟨j, Or.inl rfl⟩ ∈ S j
  then 1 else 0

variable {p : (K → A) → ℝ} {c : ℝ} {φ : ∀ v, (T.δ v → A) → ℝ}

/-- The conditioned state of a site-factor law as a product of local factors. -/
theorem condState_eq (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) (S : K → Finset A) (z : T.Conf A) :
    T.condState p S z = √c * (∏ v, √(φ v (z v))) * ∏ j, T.E S j z := by
  by_cases hz : T.Consistent z
  · have hE : ∀ j, T.E S j z = if T.glob z j ∈ S j then 1 else 0 := fun j => by
      simp [E, glob, hz j]
    rw [condState, amp, T.sum_loc_of_consistent _ hz,
      Finset.prod_congr rfl fun j _ => hE j, Finset.prod_boole]
    by_cases hS : ∀ k, T.glob z k ∈ S k
    · rw [if_pos hS, if_pos (show ∀ i ∈ (univ : Finset K), T.glob z i ∈ S i from fun i _ => hS i),
        mul_one, hp, T.loc_glob hz, Real.sqrt_mul hc,
        Real.sqrt_prod _ fun v _ => hφ v (z v)]
    · rw [if_neg hS, if_neg (show ¬ ∀ i ∈ (univ : Finset K), T.glob z i ∈ S i from
        fun h => hS fun i => h i (mem_univ i)), mul_zero]
  · rw [condState, amp, T.sum_loc_of_not_consistent _ hz]
    simp only [Consistent, not_forall] at hz
    obtain ⟨j, hj⟩ := hz
    rw [Finset.prod_eq_zero (f := fun j => T.E S j z) (mem_univ j) (by simp [E, hj]), mul_zero]

/-- One term of the decomposition at the cut of edge `k`: the letter of `k` is `d`. -/
def summand (k : K) (S : K → Finset A) (c : ℝ) (φ : ∀ v, (T.δ v → A) → ℝ) (t : ℝ) (d : A)
    (z : T.Conf A) : ℝ :=
  t * √c * (∏ v, √(φ v (z v))) * (∏ j ∈ univ.erase k, T.E S j z) *
    (if z (T.e1 k) ⟨k, Or.inl rfl⟩ = d then 1 else 0) *
    (if z (T.e2 k) ⟨k, Or.inr rfl⟩ = d then 1 else 0)

theorem smul_condState_eq (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) (S : K → Finset A) (k : K) (t : ℝ)
    (z : T.Conf A) :
    t * T.condState p S z = ∑ d ∈ S k, T.summand k S c φ t d z := by
  have hk : T.E S k z = ∑ d ∈ S k, (if z (T.e1 k) ⟨k, Or.inl rfl⟩ = d then (1 : ℝ) else 0) *
      (if z (T.e2 k) ⟨k, Or.inr rfl⟩ = d then 1 else 0) := ind_sum (S k) _ _
  rw [T.condState_eq hc hφ hp, ← Finset.mul_prod_erase _ (fun j => T.E S j z) (mem_univ k), hk]
  simp only [summand, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  ring

/-- A function of the configuration that reads only the vertices `v1`, `v2`, both on the same
side of the cut at `k`, is a product of a row and a column function. -/
theorem isProd_two (k : K) (G : T.Conf A → ℝ) (v1 v2 : V)
    (hG : ∀ z z' : T.Conf A, z v1 = z' v1 → z v2 = z' v2 → G z = G z')
    (h : v1 ∈ T.side k ↔ v2 ∈ T.side k) :
    IsProd (fun (a : T.Row A k) (b : T.Col A k) => G (T.merge a b)) := by
  by_cases h1 : v1 ∈ T.side k
  · have h2 := h.1 h1
    exact isProd_of_row fun a b b' => hG _ _ (by simp [merge, h1]) (by simp [merge, h2])
  · have h2 : v2 ∉ T.side k := fun h2 => h1 (h.2 h2)
    exact isProd_of_col fun a a' b => hG _ _ (by simp [merge, h1]) (by simp [merge, h2])

theorem isProd_summand (k : K) (S : K → Finset A) (c : ℝ) (φ : ∀ v, (T.δ v → A) → ℝ) (t : ℝ)
    (d : A) : IsProd (fun (a : T.Row A k) (b : T.Col A k) => T.summand k S c φ t d (T.merge a b)) := by
  simp only [summand]
  refine IsProd.mul (IsProd.mul (IsProd.mul (IsProd.mul (isProd_const _) ?_) ?_) ?_) ?_
  · exact isProd_prod univ (fun v a b => √(φ v (T.merge a b v))) fun v _ =>
      T.isProd_two k (fun z => √(φ v (z v))) v v (fun z z' h _ => by simp only [h]) Iff.rfl
  · exact isProd_prod (univ.erase k) (fun j a b => T.E S j (T.merge a b)) fun j hj =>
      T.isProd_two k (T.E S j) (T.e1 j) (T.e2 j) (fun z z' h1 h2 => by simp only [E, h1, h2])
        (T.sep k j (Finset.ne_of_mem_erase hj))
  · exact T.isProd_two k (fun z => if z (T.e1 k) ⟨k, Or.inl rfl⟩ = d then 1 else 0)
      (T.e1 k) (T.e1 k) (fun z z' h _ => by simp only [h]) Iff.rfl
  · exact T.isProd_two k (fun z => if z (T.e2 k) ⟨k, Or.inr rfl⟩ = d then 1 else 0)
      (T.e2 k) (T.e2 k) (fun z z' h _ => by simp only [h]) Iff.rfl

/-- Every multiple of the conditioned state has cut rank at most `max_k |S k|`. -/
theorem cond_mem_ttns_smul (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) (S : K → Finset A) (t : ℝ) {r : ℕ}
    (hS : ∀ k, (S k).card ≤ r) : (fun z => t * T.condState p S z) ∈ T.TTNS A r := by
  simp only [TTNS, Set.mem_setOf_eq]
  intro k
  have key : ∀ d : A, ∃ u : T.Row A k → ℝ, ∃ w : T.Col A k → ℝ,
      ∀ a b, T.summand k S c φ t d (T.merge a b) = u a * w b :=
    fun d => T.isProd_summand k S c φ t d
  choose u w huw using key
  have hM : T.mat k (fun z => t * T.condState p S z) =
      Matrix.of (fun a (d : S k) => u d a) * Matrix.of (fun (d : S k) b => w d b) := by
    ext a b
    simp only [mat, Matrix.of_apply, Matrix.mul_apply]
    rw [T.smul_condState_eq hc hφ hp S k t, ← Finset.sum_coe_sort (S k)]
    exact Finset.sum_congr rfl fun d _ => huw d a b
  rw [hM]
  calc _ ≤ (Matrix.of fun a (d : S k) => u d a).rank := Matrix.rank_mul_le_left _ _
    _ ≤ Fintype.card (S k) := Matrix.rank_le_card_width _
    _ = (S k).card := Fintype.card_coe _
    _ ≤ r := hS k

/-- Conditioning a site-factor law on sets `S k` of at most `r` letters gives a state of
`TTNS A r`. -/
theorem cond_mem_ttns (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) (S : K → Finset A) {r : ℕ}
    (hS : ∀ k, (S k).card ≤ r) : T.condState p S ∈ T.TTNS A r := by
  simpa only [one_mul] using T.cond_mem_ttns_smul hc hφ hp S 1 hS

/-- The overlap of the conditioned state with `ψ_p` and its squared norm both equal
`Pr_p[x k ∈ S k for all k]`. -/
theorem overlap_cond (hp0 : ∀ x, 0 ≤ p x) (S : K → Finset A) :
    ip (T.condState p S) (T.state p) = probIn p S ∧ nrm2 (T.condState p S) = probIn p S := by
  constructor
  · simp only [ip, condState, state, probIn]
    rw [T.sum_amp_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [T.amp_loc]
    split_ifs
    · exact Real.mul_self_sqrt (hp0 x)
    · exact zero_mul _
  · simp only [nrm2, sq, condState, probIn]
    rw [T.sum_amp_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [T.amp_loc]
    split_ifs
    · exact Real.mul_self_sqrt (hp0 x)
    · exact zero_mul _

theorem far_bound_pos (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) {r : ℕ} {ε : ℝ} (hfar : T.Far r ε (T.state p))
    (S : K → Finset A) (hS : ∀ k, (S k).card ≤ r) (hP : 0 < probIn p S) :
    ε ^ 2 ≤ 1 - probIn p S := by
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    rw [hp]; exact mul_nonneg hc (Finset.prod_nonneg fun v _ => hφ v _)
  obtain ⟨hip, hn⟩ := T.overlap_cond hp0 S
  have hsq : 0 < √(probIn p S) := Real.sqrt_pos.2 hP
  have hmem := T.cond_mem_ttns_smul hc hφ hp S (√(probIn p S))⁻¹ hS
  have h1 : nrm2 (fun z => (√(probIn p S))⁻¹ * T.condState p S z) = 1 := by
    simp only [nrm2] at hn ⊢
    simp only [mul_pow]
    rw [← Finset.mul_sum, hn, inv_pow, Real.sq_sqrt hP.le, inv_mul_cancel₀ hP.ne']
  have h2 : ip (fun z => (√(probIn p S))⁻¹ * T.condState p S z) (T.state p) = √(probIn p S) := by
    simp only [ip] at hip ⊢
    simp only [mul_assoc]
    rw [← Finset.mul_sum, hip, inv_mul_eq_iff_eq_mul₀ hsq.ne', Real.mul_self_sqrt hP.le]
  have := hfar _ hmem h1
  rw [h2, Real.sq_sqrt hP.le] at this
  linarith

/-- Step (ii): if the classical tree state `ψ_p` of a normalized site-factor law is `ε`-far from
`TTNS A r` with `r ≥ 1`, then every choice of sets `S k` of at most `r` letters is left with
probability at least `ε²`. -/
theorem far_imp_U {r : ℕ} (hr : 1 ≤ r) (hc : 0 ≤ c) (hφ : ∀ v y, 0 ≤ φ v y)
    (hp : ∀ x, p x = c * ∏ v, φ v (T.loc x v)) (hsum : ∑ x, p x = 1) {ε : ℝ}
    (hfar : T.Far r ε (T.state p)) (S : K → Finset A) (hS : ∀ k, (S k).card ≤ r) :
    ε ^ 2 ≤ ∑ y, if ∃ k, y k ∉ S k then p y else 0 := by
  have hp0 : ∀ x, 0 ≤ p x := fun x => by
    rw [hp]; exact mul_nonneg hc (Finset.prod_nonneg fun v _ => hφ v _)
  have hsplit : (∑ y, if ∃ k, y k ∉ S k then p y else 0) = 1 - probIn p S := by
    rw [← hsum, probIn, eq_sub_iff_add_eq, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases h : ∀ k, y k ∈ S k
    · rw [if_neg (show ¬ ∃ k, y k ∉ S k from fun ⟨k, hk⟩ => hk (h k)), if_pos h, zero_add]
    · rw [if_pos (show ∃ k, y k ∉ S k by push_neg at h; exact h), if_neg h, add_zero]
  rw [hsplit]
  have hP0 : 0 ≤ probIn p S := Finset.sum_nonneg fun y _ => ite_nonneg (hp0 y) le_rfl
  rcases hP0.lt_or_eq with hP | hP
  · exact T.far_bound_pos hc hφ hp hfar S hS hP
  · rw [← hP, sub_zero]
    obtain ⟨x0, hx0⟩ : ∃ x, 0 < p x := by
      by_contra hne
      push_neg at hne
      have : ∑ x, p x ≤ 0 := Finset.sum_nonpos fun x _ => hne x
      linarith
    have hS0 : ∀ k, ({x0 k} : Finset A).card ≤ r := fun k => by
      rw [Finset.card_singleton]; exact hr
    have h1 : p x0 = if ∀ k, x0 k ∈ ({x0 k} : Finset A) then p x0 else 0 := by
      rw [if_pos (show ∀ k, x0 k ∈ ({x0 k} : Finset A) from fun k => Finset.mem_singleton_self _)]
    have h2 : (if ∀ k, x0 k ∈ ({x0 k} : Finset A) then p x0 else 0) ≤
        probIn p (fun k => {x0 k}) :=
      Finset.single_le_sum (f := fun y => if ∀ k, y k ∈ ({x0 k} : Finset A) then p y else 0)
        (fun y _ => ite_nonneg (hp0 y) le_rfl) (Finset.mem_univ x0)
    have hP' : 0 < probIn p (fun k => {x0 k}) := by linarith
    have := T.far_bound_pos hc hφ hp hfar _ hS0 hP'
    linarith

end CutTree

/-! ### Content -/

open CutTree

/-- One edge between two vertices; the cut at the edge is `{0}`. -/
def ex : CutTree (Fin 2) Unit where
  e1 _ := 0
  e2 _ := 1
  ne _ := by simp
  side _ := {0}
  cross _ := by simp
  sep k j h := absurd (Subsingleton.elim j k) h

@[simp] theorem ex_e1 (j : Unit) : ex.e1 j = 0 := rfl
@[simp] theorem ex_e2 (j : Unit) : ex.e2 j = 1 := rfl
@[simp] theorem ex_side (j : Unit) : ex.side j = {0} := rfl

/-- The uniform law on the two letters of the edge. -/
def exP : (Unit → Fin 2) → ℝ := fun _ => 1 / 2

/-- Its site factors. -/
def exφ : ∀ v : Fin 2, (ex.δ v → Fin 2) → ℝ := fun _ _ => 1

theorem ex_law : ∀ x, exP x = 1 / 2 * ∏ v, exφ v (ex.loc x v) := by
  intro x; simp [exP, exφ]

theorem ex_sum : ∑ x, exP x = 1 := by
  norm_num [exP]

/-- Row configuration with letter `i`. -/
def exRc (i : Fin 2) : ex.Row (Fin 2) () := fun _ _ => i

/-- Column configuration with letter `l`. -/
def exCc (l : Fin 2) : ex.Col (Fin 2) () := fun _ _ => l

theorem ex_mat (i l : Fin 2) :
    ex.mat () (ex.state exP) (exRc i) (exCc l) = if i = l then √(1 / 2) else 0 := by
  simp only [mat, Matrix.of_apply, state, amp]
  by_cases h : i = l
  · subst h
    have hz : ex.Consistent (ex.merge (exRc i) (exCc i)) := by
      intro j; simp [CutTree.merge, exRc, exCc]
    rw [ex.sum_loc_of_consistent _ hz, if_pos rfl]
    rfl
  · have hz : ¬ ex.Consistent (ex.merge (exRc i) (exCc l)) := by
      intro hc
      apply h
      have := hc ()
      simpa [CutTree.merge, exRc, exCc] using this
    rw [ex.sum_loc_of_not_consistent _ hz, if_neg h]

/-- Selects the rows `exRc i`, scaled by `√2`. -/
def exPm : Matrix (Fin 2) (ex.Row (Fin 2) ()) ℝ := Matrix.of fun i a => if a = exRc i then √2 else 0

/-- Selects the columns `exCc l`. -/
def exQm : Matrix (ex.Col (Fin 2) ()) (Fin 2) ℝ := Matrix.of fun b l => if b = exCc l then 1 else 0

/-- The classical tree state of the uniform law on one edge has cut rank two. -/
theorem ex_not_mem : ex.state exP ∉ ex.TTNS (Fin 2) 1 := by
  intro h
  have hk : (ex.mat () (ex.state exP)).rank ≤ 1 :=
    (show ∀ k, (ex.mat k (ex.state exP)).rank ≤ 1 from h) ()
  have hPMQ : exPm * ex.mat () (ex.state exP) * exQm = 1 := by
    ext i l
    simp only [Matrix.mul_apply, exPm, exQm, Matrix.of_apply, ite_mul, zero_mul, mul_ite,
      mul_zero, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [ex_mat, Matrix.one_apply]
    split_ifs
    · rw [← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
    · simp
  have h2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).rank ≤ 1 := by
    rw [← hPMQ]
    exact (Matrix.rank_mul_le_left _ _).trans ((Matrix.rank_mul_le_right _ _).trans hk)
  rw [Matrix.rank_one, Fintype.card_fin] at h2
  omega

#print axioms CutTree.far_imp_U
#print axioms CutTree.cond_mem_ttns
#print axioms CutTree.overlap_cond
#print axioms ex_not_mem
#print axioms ex_law
#print axioms ex_sum

end

end TTNSTest
