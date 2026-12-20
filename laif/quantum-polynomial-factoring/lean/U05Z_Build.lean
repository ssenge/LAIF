import Mathlib
import U05T1_Main
import U05CM_Levels

/-!
# The executable recursion of the distinct-degree stage

A state is a multiplier `s` and the list `degs` of irreducible degrees of the current factor. The Frobenius map
`sigma` acts on a factor of degree `x` as an automorphism of the field with `q ^ x` elements, so `sigma ^ s` has
order `x / gcd x s` there, and on the whole factor the order is the lcm of these numbers (`pord`).

One step of the recursion, from a state of order `d > 1`:

* the factors whose order has, for every prime of `d`, a smaller exponent than `d` form the child with the same
  multiplier (`dropSet`);
* the remaining factors are cut into classes by repeatedly taking the largest degree `m` and the divisors of `m`
  among the remaining degrees (`classes`); the class of `m` is the child with multiplier `m`, on which `sigma ^ m`
  is the identity.

If some class degree is not at least `2 * s` and at most `n`, the node is left without children. A fuel argument
bounds the recursion.
-/

namespace U05Z.Rec
open PolyFactor U05T1

/-! ## Orders -/

/-- The order of `sigma ^ s` on a factor of degree `x`. -/
def ord (s x : ℕ) : ℕ := x / Nat.gcd x s

/-- The order of `sigma ^ s` on a factor with irreducible degrees `degs`. -/
def pord (s : ℕ) (degs : List ℕ) : ℕ := lcmList (degs.map (ord s))

theorem ord_pos {s x : ℕ} (hx : 0 < x) : 0 < ord s x :=
  Nat.div_pos (Nat.le_of_dvd hx (Nat.gcd_dvd_left x s)) (Nat.gcd_pos_of_pos_left _ hx)

theorem ord_dvd (s x : ℕ) : ord s x ∣ x := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left x s)

theorem ord_eq_one_of_dvd {s x : ℕ} (hx : 0 < x) (h : x ∣ s) : ord s x = 1 := by
  unfold ord
  rw [Nat.gcd_eq_left h]
  exact Nat.div_self hx

theorem lcmList_dvd : ∀ {l : List ℕ} {M : ℕ}, (∀ x ∈ l, x ∣ M) → lcmList l ∣ M
  | [], _, _ => by simp [lcmList]
  | a :: l, M, h => by
    simp only [lcmList]
    exact Nat.lcm_dvd (h a (by simp)) (lcmList_dvd fun x hx => h x (by simp [hx]))

theorem pord_dvd_lcmList (s : ℕ) (degs : List ℕ) : pord s degs ∣ lcmList degs := by
  refine lcmList_dvd fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact (ord_dvd s x).trans (dvd_lcmList hx)

theorem pord_eq_one_of_dvd {s : ℕ} {degs : List ℕ} (hpos : ∀ x ∈ degs, 0 < x) (h : ∀ x ∈ degs, x ∣ s) :
    pord s degs = 1 := by
  unfold pord
  have : degs.map (ord s) = degs.map (fun _ => 1) :=
    List.map_congr_left fun x hx => ord_eq_one_of_dvd (hpos x hx) (h x hx)
  rw [this]
  clear this hpos h
  induction degs with
  | nil => simp [lcmList]
  | cons a l ih => simpa [lcmList] using ih

theorem pord_dvd_of_sublist {s : ℕ} {A B : List ℕ} (h : ∀ x ∈ A, x ∈ B) : pord s A ∣ pord s B := by
  refine lcmList_dvd fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact dvd_lcmList (List.mem_map.2 ⟨x, h x hx, rfl⟩)

theorem lcmList_pos : ∀ {l : List ℕ}, (∀ x ∈ l, 0 < x) → 0 < lcmList l
  | [], _ => by simp [lcmList]
  | a :: l, h => by
    simp only [lcmList]
    exact Nat.lcm_pos (h a (by simp)) (lcmList_pos fun x hx => h x (by simp [hx]))

theorem pord_pos {s : ℕ} {degs : List ℕ} (h : ∀ x ∈ degs, 0 < x) : 0 < pord s degs :=
  lcmList_pos fun y hy => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
    exact ord_pos (h x hx)

theorem lcmList_factorization_le {l : List ℕ} (hl : ∀ x ∈ l, 0 < x) {p b : ℕ}
    (h : ∀ x ∈ l, x.factorization p ≤ b) : (lcmList l).factorization p ≤ b := by
  induction l with
  | nil => simp [lcmList]
  | cons a l ih =>
    have hl' : ∀ x ∈ l, 0 < x := fun x hx => hl x (by simp [hx])
    simp only [lcmList]
    rw [Nat.factorization_lcm (hl a (by simp)).ne' (lcmList_pos hl').ne']
    simp only [Finsupp.sup_apply]
    exact sup_le (h a (by simp)) (ih hl' fun x hx => h x (by simp [hx]))

/-! ## The two kinds of children -/

/-- The factors on which every prime exponent of the order `d` strictly drops. -/
def drops (s d x : ℕ) : Prop := ∀ p ∈ d.primeFactors, (ord s x).factorization p < d.factorization p

instance (s d x : ℕ) : Decidable (drops s d x) := by unfold drops; infer_instance

/-- The degrees whose order has a smaller exponent than `d` at every prime of `d`. -/
def dropSet (s : ℕ) (degs : List ℕ) : List ℕ := degs.filter fun x => decide (drops s (pord s degs) x)

/-- The other degrees. -/
def restSet (s : ℕ) (degs : List ℕ) : List ℕ := degs.filter fun x => !decide (drops s (pord s degs) x)

theorem dropSet_perm (s : ℕ) (degs : List ℕ) : (dropSet s degs ++ restSet s degs).Perm degs :=
  List.filter_append_perm _ _

/-- Classes of a list of degrees: the largest degree `m`, the degrees dividing `m`, then the same for the rest. -/
def classes : ℕ → List ℕ → List (ℕ × List ℕ)
  | 0, _ => []
  | f + 1, l =>
    if l = [] then [] else
      (l.foldr max 0, l.filter fun y => decide (y ∣ l.foldr max 0)) ::
        classes f (l.filter fun y => !decide (y ∣ l.foldr max 0))

theorem mem_foldr_max : ∀ {l : List ℕ}, l ≠ [] → l.foldr max 0 ∈ l
  | [], h => absurd rfl h
  | [a], _ => by simp
  | a :: b :: l, _ => by
    have ih := mem_foldr_max (l := b :: l) (by simp)
    rw [List.foldr_cons]
    rcases max_choice a (List.foldr max 0 (b :: l)) with h | h
    · rw [h]; simp
    · rw [h]; exact List.mem_cons_of_mem _ ih

theorem le_foldr_max : ∀ {l : List ℕ} {y : ℕ}, y ∈ l → y ≤ l.foldr max 0
  | [], _, h => by simp at h
  | a :: l, y, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact (le_foldr_max h).trans (le_max_right _ _)

theorem classes_cover : ∀ (f : ℕ) (l : List ℕ), l.length ≤ f →
    (((classes f l).map Prod.snd).flatten).Perm l
  | 0, l, h => by
    have : l = [] := List.length_eq_zero_iff.1 (by omega)
    subst this; simp [classes]
  | f + 1, l, h => by
    by_cases hl : l = []
    · subst hl; simp [classes]
    set m := l.foldr max 0 with hm
    have hmem : m ∈ l := mem_foldr_max hl
    have hperm := List.filter_append_perm (fun y => decide (y ∣ m)) l
    have hC : l.filter (fun y => decide (y ∣ m)) ≠ [] := by
      intro he
      have : m ∈ l.filter (fun y => decide (y ∣ m)) := by simp [hmem]
      rw [he] at this; simp at this
    have hlen : (l.filter fun y => !decide (y ∣ m)).length < l.length := by
      have h1 := hperm.length_eq
      have h2 : 0 < (l.filter (fun y => decide (y ∣ m))).length := List.length_pos_iff.2 hC
      simp only [List.length_append] at h1
      omega
    have ih := classes_cover f (l.filter fun y => !decide (y ∣ m)) (by omega)
    simp only [classes, hl, ite_false, List.map_cons, List.flatten_cons]
    exact (List.Perm.append_left _ ih).trans hperm

theorem classes_spec : ∀ (f : ℕ) (l : List ℕ) (c : ℕ × List ℕ), c ∈ classes f l →
    c.1 ∈ l ∧ c.2 ≠ [] ∧ (∀ y ∈ c.2, y ∈ l ∧ y ∣ c.1)
  | 0, l, c, h => by simp [classes] at h
  | f + 1, l, c, h => by
    by_cases hl : l = []
    · subst hl; simp [classes] at h
    set m := l.foldr max 0 with hm
    have hmem : m ∈ l := mem_foldr_max hl
    simp only [classes, hl, ite_false, List.mem_cons] at h
    rcases h with rfl | h
    · refine ⟨hmem, ?_, ?_⟩
      · intro he
        have he' : l.filter (fun y => decide (y ∣ m)) = [] := he
        have : m ∈ l.filter (fun y => decide (y ∣ m)) := by simp [hmem]
        rw [he'] at this
        simp at this
      · intro y hy
        simp only [List.mem_filter, decide_eq_true_eq] at hy
        exact hy
    · obtain ⟨h1, h2, h3⟩ := classes_spec f _ c h
      refine ⟨?_, h2, ?_⟩
      · exact (List.mem_filter.1 h1).1
      · intro y hy
        exact ⟨(List.mem_filter.1 (h3 y hy).1).1, (h3 y hy).2⟩

/-! ## The recursion -/

/-- The recursion tree from the state `(s, degs)` with fuel `f`. -/
def build (n : ℕ) : ℕ → ℕ → List ℕ → RT
  | 0, s, degs => RT.mk (pord s degs) s degs []
  | f + 1, s, degs =>
    if pord s degs ≤ 1 then RT.mk (pord s degs) s degs []
    else
      let A := dropSet s degs
      let B := restSet s degs
      if ∀ c ∈ classes B.length B, 2 * s ≤ c.1 ∧ c.1 ≤ n then
        RT.mk (pord s degs) s degs
          ((if A = [] then [] else [build n f s A]) ++
            (classes B.length B).map fun c => build n f c.1 c.2)
      else RT.mk (pord s degs) s degs []

/-- The executable recursion of the distinct-degree stage on the degrees of a factor, with multiplier `1`. -/
def buildTree (n : ℕ) (degs : List ℕ) : RT := build n (2 * Nat.log 2 n + 2) 1 degs

theorem build_node (n : ℕ) : ∀ (f s : ℕ) (degs : List ℕ),
    ∃ kids, build n f s degs = RT.mk (pord s degs) s degs kids
  | 0, s, degs => ⟨[], rfl⟩
  | f + 1, s, degs => by
    simp only [build]
    split_ifs <;> exact ⟨_, rfl⟩

theorem build_d (n f s : ℕ) (degs : List ℕ) : (build n f s degs).d = pord s degs := by
  obtain ⟨k, hk⟩ := build_node n f s degs; rw [hk]; rfl

theorem build_s (n f s : ℕ) (degs : List ℕ) : (build n f s degs).s = s := by
  obtain ⟨k, hk⟩ := build_node n f s degs; rw [hk]; rfl

theorem build_degs (n f s : ℕ) (degs : List ℕ) : (build n f s degs).degs = degs := by
  obtain ⟨k, hk⟩ := build_node n f s degs; rw [hk]; rfl

end U05Z.Rec
