import Mathlib

namespace U13W1

/-- Coefficientwise sum of two coefficient lists. -/
def padd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Scalar multiple of a coefficient list. -/
def smul (a : ℤ) (q : List ℤ) : List ℤ := q.map (a * ·)

/-- Product of two coefficient lists. -/
def pmul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | a :: p, q => padd (smul a q) (0 :: pmul p q)

/-- Reduction by the relation `z ^ H = -1`: coefficients of index `H + i` are subtracted from
those of index `i`. -/
def fold1 (H : ℕ) (r : List ℤ) : List ℤ := padd (r.take H) ((r.drop H).map (fun x => -x))

/-- Three reductions in a row, which brings every list of length below `4 * H` to length at
most `H`. -/
def fold (H : ℕ) (r : List ℤ) : List ℤ := fold1 H (fold1 H (fold1 H r))

/-- Multiplication by `z ^ t`, reduced. -/
def mulZ (H t : ℕ) (q : List ℤ) : List ℤ := fold H (List.replicate t 0 ++ q)

/-- Monomial `c * z ^ k` as a list. -/
def mono (k : ℕ) (c : ℤ) : List ℤ := List.replicate k 0 ++ [c]

/-- The terms `c_k * z ^ ((i + k) * t)` of a substitution, before reduction. -/
def conjAux (H t : ℕ) : ℕ → List ℤ → List ℤ
  | _, [] => []
  | i, c :: cs => padd (mono ((t * i) % (2 * H)) c) (conjAux H t (i + 1) cs)

/-- The substitution `z ↦ z ^ t`. -/
def conj (H t : ℕ) (p : List ℤ) : List ℤ := fold H (conjAux H t 0 p)

/-- One doubling step: `p * conj p`, reduced. -/
def step (H t : ℕ) (p : List ℤ) : List ℤ := fold H (pmul p (conj H t p))

section Eval
variable {R : Type*} [CommRing R] (z : R)

/-- Horner evaluation of a coefficient list at `z`. -/
def ev : List ℤ → R
  | [] => 0
  | a :: p => (a : R) + z * ev p

variable {z}

lemma ev_padd : ∀ p q : List ℤ, ev z (padd p q) = ev z p + ev z q
  | [], q => by simp [padd, ev]
  | a :: p, [] => by simp [padd, ev]
  | a :: p, b :: q => by
    simp only [padd, ev, ev_padd p q]; push_cast; ring

lemma ev_smul (a : ℤ) : ∀ q : List ℤ, ev z (smul a q) = (a : R) * ev z q
  | [] => by simp [smul, ev]
  | b :: q => by
    have := ev_smul a q
    simp only [smul, List.map_cons, ev] at this ⊢
    push_cast; rw [this]; ring

lemma ev_pmul (q : List ℤ) : ∀ p : List ℤ, ev z (pmul p q) = ev z p * ev z q
  | [] => by simp [pmul, ev]
  | a :: p => by
    simp only [pmul, ev_padd, ev_smul, ev, ev_pmul q p]; ring

lemma ev_append : ∀ (l m : List ℤ), ev z (l ++ m) = ev z l + z ^ l.length * ev z m
  | [], m => by simp [ev]
  | a :: l, m => by
    simp only [List.cons_append, ev, ev_append l m, List.length_cons]; ring

lemma ev_replicate_zero (t : ℕ) (q : List ℤ) :
    ev z (List.replicate t 0 ++ q) = z ^ t * ev z q := by
  rw [ev_append]
  have : ev z (List.replicate t 0) = (0 : R) := by
    induction t with
    | zero => simp [ev]
    | succ t ih => simp [List.replicate_succ, ev, ih]
  simp [this]

lemma ev_neg_map : ∀ l : List ℤ, ev z (l.map (fun x => -x)) = - ev z l
  | [] => by simp [ev]
  | a :: l => by simp only [List.map_cons, ev, ev_neg_map l]; push_cast; ring

lemma ev_fold1 {H : ℕ} (hz : z ^ H = -1) (r : List ℤ) : ev z (fold1 H r) = ev z r := by
  have h := ev_append (z := z) (r.take H) (r.drop H)
  rw [List.take_append_drop] at h
  rw [fold1, ev_padd, ev_neg_map, h]
  by_cases hl : H ≤ r.length
  · rw [List.length_take_of_le hl, hz]; ring
  · have : r.drop H = [] := List.drop_eq_nil_of_le (by omega)
    simp [this, ev]

lemma ev_fold {H : ℕ} (hz : z ^ H = -1) (r : List ℤ) : ev z (fold H r) = ev z r := by
  rw [fold, ev_fold1 hz, ev_fold1 hz, ev_fold1 hz]

lemma ev_mulZ {H : ℕ} (hz : z ^ H = -1) (t : ℕ) (q : List ℤ) :
    ev z (mulZ H t q) = z ^ t * ev z q := by
  rw [mulZ, ev_fold hz, ev_replicate_zero]

lemma ev_mono' (k : ℕ) (c : ℤ) : ev z (mono k c) = c * z ^ k := by
  rw [mono, ev_append]
  have : ev z (List.replicate k 0) = (0 : R) := by
    induction k with
    | zero => simp [ev]
    | succ t ih => simp [List.replicate_succ, ev, ih]
  simp [this, ev]; ring

lemma ev_conjAux {H : ℕ} (hz : z ^ H = -1) (t : ℕ) (σ : R →+* R) (hσ : σ z = z ^ t) :
    ∀ (cs : List ℤ) (i : ℕ), ev z (conjAux H t i cs) = σ (z ^ i * ev z cs)
  | [], i => by simp [conjAux, ev]
  | c :: cs, i => by
    have h2 : z ^ (2 * H) = 1 := by rw [pow_mul']; simp [hz]
    have hm : z ^ ((t * i) % (2 * H)) = z ^ (t * i) := by
      conv_rhs => rw [← Nat.mod_add_div (t * i) (2 * H), pow_add, pow_mul, h2, one_pow, mul_one]
    rw [conjAux, ev_padd, ev_mono', hm, ev_conjAux hz t σ hσ cs (i + 1)]
    simp only [ev, mul_add, map_add, map_mul, map_pow, hσ, map_intCast, pow_succ]
    rw [← pow_mul]; ring

lemma ev_conj {H : ℕ} (hz : z ^ H = -1) (t : ℕ) (σ : R →+* R) (hσ : σ z = z ^ t)
    (p : List ℤ) : σ (ev z p) = ev z (conj H t p) := by
  rw [conj, ev_fold hz, ev_conjAux hz t σ hσ]; simp

lemma ev_step {H : ℕ} (hz : z ^ H = -1) (t : ℕ) (σ : R →+* R) (hσ : σ z = z ^ t) (p : List ℤ) :
    ev z (step H t p) = ev z p * σ (ev z p) := by
  rw [step, ev_fold hz, ev_pmul, ev_conj hz t σ hσ]

end Eval

end U13W1
