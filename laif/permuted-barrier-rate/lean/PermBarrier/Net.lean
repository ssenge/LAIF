import PermBarrier.Scalar

/-!
# The network of a student and the path formula
-/

open MeasureTheory

namespace PermBarrier

variable {d m M : ℕ}

lemma inner_w (h : M ≤ d) (r : ℝ) (j : Fin M) (x : EuclideanSpace ℝ (Fin d)) :
    inner ℝ (r • teacher h j) x = r * x (Fin.castLE h j) := by
  simp [teacher, EuclideanSpace.inner_single_left, real_inner_smul_left]

lemma net_teacher (h : M ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    net (teacher h) x = ∑ j : Fin M, relu (x (Fin.castLE h j)) := by
  unfold net
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have := inner_w h 1 j x
  rw [one_smul, one_mul] at this
  rw [this]

lemma net_student (h : M ≤ d) (A : Student m M) (x : EuclideanSpace ℝ (Fin d)) :
    net (A.weights h) x = net (teacher h) x := by
  rw [net_teacher]
  unfold net
  have h1 : ∀ i, relu (inner ℝ (A.weights h i) x) = ∑ j : Fin M,
      (if A.ty i = j then A.r i else 0) * relu (x (Fin.castLE h j)) := by
    intro i
    unfold Student.weights
    rw [inner_w, relu_mul (A.nonneg i)]
    simp
  simp_rw [h1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [← Finset.sum_mul, A.sum_one j, one_mul]

lemma net_student_perm (h : M ≤ d) (B : Student m M) (σ : Equiv.Perm (Fin m))
    (x : EuclideanSpace ℝ (Fin d)) :
    ∑ i, relu (inner ℝ (B.weights h (σ i)) x) = net (teacher h) x := by
  rw [← net_student h B x]
  unfold net
  exact Equiv.sum_comp σ (fun i => relu (inner ℝ (B.weights h i) x))

/-- The weights on the segment between `A` and the permuted `B`. -/
noncomputable def pathW (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) (t : ℝ) :
    Fin m → EuclideanSpace ℝ (Fin d) :=
  fun i => t • A.weights h i + (1 - t) • B.weights h (σ i)

lemma path_diff (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) (x : EuclideanSpace ℝ (Fin d)) :
    net (teacher h) x - net (pathW h A B σ t) x =
      ∑ i, gg (t * (A.r i * x (Fin.castLE h (A.ty i))))
        ((1 - t) * (B.r (σ i) * x (Fin.castLE h (B.ty (σ i))))) := by
  have ht1 : 0 ≤ t := ht.1
  have ht2 : 0 ≤ 1 - t := by linarith [ht.2]
  have hin : ∀ i, inner ℝ (pathW h A B σ t i) x =
      t * (A.r i * x (Fin.castLE h (A.ty i))) + (1 - t) * (B.r (σ i) * x (Fin.castLE h (B.ty (σ i)))) := by
    intro i
    unfold pathW Student.weights
    rw [inner_add_left, smul_smul, smul_smul, inner_w, inner_w]
    ring
  have hA : ∑ i, relu (t * (A.r i * x (Fin.castLE h (A.ty i)))) = t * net (teacher h) x := by
    rw [← net_student h A x, net, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [relu_mul ht1]
    unfold Student.weights; rw [inner_w]
  have hB : ∑ i, relu ((1 - t) * (B.r (σ i) * x (Fin.castLE h (B.ty (σ i))))) =
      (1 - t) * net (teacher h) x := by
    rw [← net_student_perm h B σ x, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [relu_mul ht2]
    unfold Student.weights; rw [inner_w]
  have hnet : net (pathW h A B σ t) x = ∑ i, relu (t * (A.r i * x (Fin.castLE h (A.ty i))) +
      (1 - t) * (B.r (σ i) * x (Fin.castLE h (B.ty (σ i))))) := by
    unfold net; exact Finset.sum_congr rfl (fun i _ => by rw [hin])
  have hgg : ∀ i, gg (t * (A.r i * x (Fin.castLE h (A.ty i))))
        ((1 - t) * (B.r (σ i) * x (Fin.castLE h (B.ty (σ i))))) =
      relu (t * (A.r i * x (Fin.castLE h (A.ty i)))) +
        relu ((1 - t) * (B.r (σ i) * x (Fin.castLE h (B.ty (σ i))))) -
        relu (t * (A.r i * x (Fin.castLE h (A.ty i))) +
          (1 - t) * (B.r (σ i) * x (Fin.castLE h (B.ty (σ i))))) := fun i => rfl
  simp_rw [hgg]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hA, hB, hnet]
  ring

lemma loss_eq_sum (h : M ≤ d) (A B : Student m M) (σ : Equiv.Perm (Fin m)) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    loss h (pathW h A B σ t) = (1 / 2) * ∫ x, (∑ i, gg (t * (A.r i * (x : EuclideanSpace ℝ (Fin d)) (Fin.castLE h (A.ty i))))
        ((1 - t) * (B.r (σ i) * (x : EuclideanSpace ℝ (Fin d)) (Fin.castLE h (B.ty (σ i)))))) ^ 2 ∂(sphereLaw d) := by
  unfold loss
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
  simp only
  rw [← path_diff h A B σ ht x, ← neg_sub, neg_sq]

end PermBarrier
