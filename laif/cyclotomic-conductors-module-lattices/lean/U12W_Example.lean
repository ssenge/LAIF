import U12W_Main

/-!
# The square lattice at conductor four

The lattice is 3ℤ[i] with the complex absolute value. The target is zero.
For γ = 4 the radius and weight are one. The first term of the upper
filtration is the vertical copy of ℤ[i], whose intersection with the
integer slice is the vertical integer line.
-/

noncomputable section
namespace U12W.Square
open CycE U12XT20 Polynomial
set_option maxHeartbeats 800000

abbrev V := EuclideanSpace ℂ (Fin 2)
abbrev Z := Fin 2 → ℤ

def lat : CycA.EucLat where
  Λ := Z
  B := LinearMap.mk₂ ℤ (fun x y : Z => ((9 * (x 0 * y 0 + x 1 * y 1) : ℤ) : ℚ))
    (by intros; simp; ring) (by intros; simp; ring)
    (by intros; simp; ring) (by intros; simp; ring)
  symm := by intros; simp; ring
  pos := by
    intro x hx
    have hor : x 0 ≠ 0 ∨ x 1 ≠ 0 := by
      by_contra! h
      exact hx (by funext i; fin_cases i <;> simp [h.1, h.2])
    have hpos : (0 : ℤ) < 9 * (x 0 * x 0 + x 1 * x 1) := by
      rcases hor with hh | hh <;> nlinarith [sq_pos_of_ne_zero hh, sq_nonneg (x 0), sq_nonneg (x 1)]
    simp only [LinearMap.mk₂_apply]
    exact_mod_cast hpos

def rot : Module.End ℤ Z where
  toFun x := ![-x 1, x 0]
  map_add' := by intros; funext i; fin_cases i <;> simp [add_comm]
  map_smul' := by intros; funext i; fin_cases i <;> simp

def module4 : CycA.ModLat lat 4 1 where
  ζ := rot
  iso := by
    intro x y
    change Z at x y
    change ((9 * ((-x 1) * (-y 1) + x 0 * y 0) : ℤ) : ℚ) =
      ((9 * (x 0 * y 0 + x 1 * y 1) : ℤ) : ℚ)
    simp [add_comm]
  root := by
    change aeval rot (cyclotomic (2 ^ (1+1)) ℤ) = 0
    rw [CycA.cyclotomic_two_pow, pow_one, map_add, map_pow, aeval_X, map_one]
    apply LinearMap.ext
    intro x
    funext i
    fin_cases i <;> simp [pow_two, Module.End.mul_apply, rot]
  rank := by
    change Module.finrank ℤ (Fin 2 → ℤ) = 1 * Nat.totient 4
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    decide

def coord (r : ℤ) : Z →ₗ[ℤ] ℂ where
  toFun x := r * ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I)
  map_add' := by intros; simp; ring
  map_smul' := by intros; simp [zsmul_eq_mul]; ring

theorem coord_sq (r : ℤ) (x : Z) :
    ‖coord r x‖ ^ 2 = (r : ℝ)^2 * ((x 0 : ℝ)^2 + (x 1 : ℝ)^2) := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [coord, Complex.mul_re, Complex.mul_im] <;> ring

theorem min_coord (r : ℤ) (z : ℂ) (hz : z ∈ LinearMap.range (coord r)) (hne : z ≠ 0) :
    (r : ℝ) ≤ ‖z‖ := by
  obtain ⟨x, rfl⟩ := hz
  have hp : (1 : ℤ) ≤ x 0 ^ 2 + x 1 ^ 2 := by
    by_cases h : x 0 = 0
    · have h' : x 1 ≠ 0 := by
        intro he
        exact hne (by simp [coord, h, he])
      have := sq_pos_of_ne_zero h'
      have := sq_nonneg (x 0)
      omega
    · have := sq_pos_of_ne_zero h
      have := sq_nonneg (x 1)
      omega
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [coord_sq]
  exact le_mul_of_one_le_right (sq_nonneg _) (by exact_mod_cast hp)

def horizontal : ℂ →ₗ[ℤ] V where
  toFun z := !₂[z, (0 : ℂ)]
  map_add' := by intros; apply PiLp.ext; intro i; fin_cases i <;> simp
  map_smul' := by intros; apply PiLp.ext; intro i; fin_cases i <;> simp

def shift : V := !₂[(0 : ℂ), 1]

def slice (i : ℕ) : Submodule ℤ V where
  carrier := {x | x 0 ∈ LinearMap.range (coord 3) ∧ x 1 ∈ LinearMap.range (coord 1) ∧
    (i = 0 → (x 1).im = 0)}
  zero_mem' := ⟨(LinearMap.range (coord 3)).zero_mem,
    (LinearMap.range (coord 1)).zero_mem, fun _ => rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨Submodule.add_mem _ hx.1 hy.1, Submodule.add_mem _ hx.2.1 hy.2.1,
      fun hi => by simp [hx.2.2 hi, hy.2.2 hi]⟩
  smul_mem' := by
    intro n x hx
    exact ⟨Submodule.smul_mem _ n hx.1, Submodule.smul_mem _ n hx.2.1,
      fun hi => by simp [zsmul_eq_mul, hx.2.2 hi]⟩

def vertical (i : ℕ) : Submodule ℤ V where
  carrier := {x | x ∈ slice i ∧ x 0 = 0}
  zero_mem' := ⟨Submodule.zero_mem _, rfl⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(slice i).add_mem hx.1 hy.1, by simp [hx.2, hy.2]⟩
  smul_mem' := by
    intro n x hx
    exact ⟨(slice i).smul_mem n hx.1, by simp [hx.2]⟩

theorem vertical_span (i : ℕ) (x : V)
    (hx : x ∈ Submodule.span ℝ (vertical i : Set V)) : x 0 = 0 := by
  let S : Submodule ℝ V :=
    { carrier := {y | y 0 = 0}
      zero_mem' := rfl
      add_mem' := by
        intro y z hy hz
        change y 0 = 0 at hy
        change z 0 = 0 at hz
        change (y+z) 0 = 0
        simp [hy, hz]
      smul_mem' := by
        intro a y hy
        change y 0 = 0 at hy
        change (a • y) 0 = 0
        simp [hy] }
  have h : Submodule.span ℝ (vertical i : Set V) ≤ S :=
    Submodule.span_le.mpr (fun _ hy => hy.2)
  exact h hx

def count (i : ℕ) : ℕ := if i = 0 then 1 else 2

def filtration (i : ℕ) : Filt V (count i) where
  F m := if m = 0 then ⊥ else if m = 1 ∨ i = 0 then vertical i else slice i
  ν m := if m = 1 then 1 else 3

theorem filtration_good (i : ℕ) : (filtration i).Good := by
  have lim : count i ≤ 2 := by unfold count; split <;> decide
  have h0 : (filtration i).F 0 = ⊥ := rfl
  have h1 : (filtration i).F 1 = vertical i := by simp [filtration]
  have h2 : 2 ≤ count i → (filtration i).F 2 = slice i := by
    intro he
    have hi : i ≠ 0 := by intro hi; simp [count, hi] at he
    simp [filtration, hi]
  have sp0 : (filtration i).span 0 = ⊥ := by simp [Filt.span, h0]
  have sp1 : ∀ x ∈ (filtration i).span 1, x 0 = 0 := by
    unfold Filt.span
    rw [h1]
    exact vertical_span i
  constructor
  · intro m
    by_cases hm : m = 0
    · rw [hm, h0]; exact bot_le
    by_cases hi : i = 0
    · simp [filtration, hm, hi]
    by_cases hm1 : m = 1
    · rw [hm1, h1, h2 (by simp [count, hi])]
      exact fun _ hx => hx.1
    simp [filtration, hm, hm1, hi]
  · exact h0
  · intro m hm he x hx hs
    have hm2 : m ≤ 2 := he.trans lim
    interval_cases m
    · simpa [sp0, h0] using hs
    · rw [h2 he] at hx
      change x ∈ (filtration i).F 1
      rw [h1]
      exact ⟨hx, sp1 x hs⟩
  · intro m hm he x hx hn
    have hm2 : m ≤ 2 := he.trans lim
    interval_cases m
    · rw [h1] at hx
      have eq : (filtration i).pieceNorm 1 x = ‖x‖ := by
        simp [Filt.pieceNorm, sp0, Submodule.starProjection_top]
      rw [eq] at hn ⊢
      have hn1 : x 1 ≠ 0 := by
        intro hz
        have hx0 : x 0 = 0 := hx.2
        have : x = 0 := by apply PiLp.ext; intro j; fin_cases j <;> simp [hx0, hz]
        exact hn (by rw [this, norm_zero])
      simpa [filtration] using (min_coord 1 _ hx.1.2.1 hn1).trans (PiLp.norm_apply_le x 1)
    · rw [h2 he] at hx
      have hn0 : x 0 ≠ 0 := by
        intro hz
        have hv : x ∈ (filtration i).span 1 :=
          Submodule.subset_span (by rw [h1]; exact ⟨hx, hz⟩)
        apply hn
        change ‖((filtration i).span 1)ᗮ.starProjection x‖ = 0
        rw [Submodule.starProjection_orthogonal_apply_eq_zero hv, norm_zero]
      have hp := sp1 _ (Submodule.starProjection_apply_mem ((filtration i).span 1) x)
      change (3 : ℝ) ≤ ‖((filtration i).span 1)ᗮ.starProjection x‖
      rw [Submodule.starProjection_orthogonal', ContinuousLinearMap.sub_apply,
        ContinuousLinearMap.one_apply]
      have hh := PiLp.norm_apply_le (x - ((filtration i).span 1).starProjection x) 0
      rw [PiLp.sub_apply, hp, sub_zero] at hh
      simpa using (min_coord 3 _ hx.1 hn0).trans hh
  · intro m hm he
    have : m = 1 := by omega
    norm_num [this, filtration]

def action (i : ℕ) : V →ₗ[ℤ] V :=
  if i = 0 then -LinearMap.id else Complex.I • (LinearMap.id : V →ₗ[ℤ] V)

theorem rotate_mem {r : ℤ} {z : ℂ} (h : z ∈ LinearMap.range (coord r)) :
    Complex.I * z ∈ LinearMap.range (coord r) := by
  obtain ⟨x, rfl⟩ := h
  refine ⟨![-x 1, x 0], ?_⟩
  simp [coord]
  <;> linear_combination -(r : ℂ) * (x 1 : ℂ) * Complex.I_sq

theorem action_map (i m : ℕ) :
    ((filtration i).F m).map (action i) = (filtration i).F m := by
  let S := (filtration i).F m
  by_cases hi : i = 0
  · have eq : ∀ x, action i x = -x := by simp [action, hi]
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [eq]
      exact S.neg_mem hx
    · intro x hx
      exact ⟨-x, S.neg_mem hx, by rw [eq, neg_neg]⟩
  have eq : ∀ x, action i x = Complex.I • x := by simp [action, hi]
  have hs : ∀ x ∈ slice i, Complex.I • x ∈ slice i := by
    intro x hx
    exact ⟨rotate_mem hx.1, rotate_mem hx.2.1, fun h => (hi h).elim⟩
  have keep : ∀ x ∈ S, Complex.I • x ∈ S := by
    intro x hx
    by_cases hm : m = 0
    · simp [S, filtration, hm] at hx
      simp [hx]
    by_cases hm1 : m = 1
    · simp only [S, filtration, if_neg hm, if_pos (Or.inl hm1 : m = 1 ∨ i = 0)] at hx ⊢
      exact ⟨hs x hx.1, by simp [hx.2]⟩
    · simp only [S, filtration, if_neg hm, if_neg (not_or.mpr ⟨hm1, hi⟩)] at hx ⊢
      exact hs x hx
  apply le_antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [eq]
    exact keep x hx
  · intro x hx
    refine ⟨-(Complex.I • x), S.neg_mem (keep x hx), ?_⟩
    rw [eq, smul_neg, smul_smul, Complex.I_mul_I, neg_one_smul, neg_neg]

def conductor (i : ℕ) := if i = 0 then 2 else 4

def level (i : ℕ) : Level V where
  s := count i
  T := filtration i
  cut := 1
  rank m := if m = 0 then 0 else if m = 1 then (conductor i).totient else 4
  det m := if m ≤ 1 then 1 else 9
  j := 0
  nd := 1
  quotient := 1
  act := action i
  canonical A := A = (filtration i).F

def exampleRun : Run ℂ V 4 1 where
  L := lat
  M := module4
  emb := coord 3
  metric := by
    intro x
    change Z at x
    change ‖coord 3 x‖ ^ 2 = (((9 * (x 0 * x 0 + x 1 * x 1) : ℤ) : ℚ) : ℝ)
    rw [coord_sq]
    push_cast
    ring
  target := 0
  ndmin := 3
  rho := 1
  w := 1
  lam := Real.sqrt 2
  t := 1
  d := conductor
  p := fun _ => 2
  chain := by
    refine ⟨rfl, ?_, by decide⟩
    intro i hi hu
    have : i = 1 := by omega
    subst i
    exact ⟨Nat.prime_two, rfl⟩
  horiz := horizontal
  shift := shift
  X := slice
  Q := level
  points := {0}

theorem minimum_three : Minimum lat 3 := by
  constructor
  · intro s _ v hp
    let x : Fin s → Z := v
    let A : Matrix (Fin s) (Fin s) ℤ :=
      Matrix.of fun i j => x i 0 * x j 0 + x i 1 * x j 1
    have hg : U12T1.gramMat lat v = (9 : ℚ) • A.map (Int.castRingHom ℚ) := by
      ext i j
      change ((9 * (x i 0 * x j 0 + x i 1 * x j 1) : ℤ) : ℚ) =
        9 * ((x i 0 * x j 0 + x i 1 * x j 1 : ℤ) : ℚ)
      rw [Int.cast_mul] <;> norm_num
    have hd : (A.map (Int.castRingHom ℚ)).det = (A.det : ℚ) :=
      (RingHom.map_det (Int.castRingHom ℚ) A).symm
    have he : sqDet lat v = (9 : ℝ)^s * (A.det : ℝ) := by
      rw [sqDet, hg, Matrix.det_smul, Fintype.card_fin, hd]
      push_cast
      <;> rfl
    rw [he] at hp ⊢
    have hpos : (0 : ℝ) < A.det := pos_of_mul_pos_right hp (by positivity)
    have hint : (0 : ℤ) < A.det := by exact_mod_cast hpos
    have hone : (1 : ℝ) ≤ A.det := by exact_mod_cast (show (1 : ℤ) ≤ A.det by omega)
    rw [pow_mul, show (3 : ℝ)^2 = 9 by norm_num]
    exact le_mul_of_one_le_right (by positivity) hone
  · let v : Fin 1 → lat.Λ := fun _ => (![1, 0] : Z)
    refine ⟨1, one_pos, v, ?_⟩
    rw [sqDet, Matrix.det_fin_one]
    change (3 : ℝ) ^ (2*1 : ℕ) = (((9 * (1 * 1 + 0 * 0) : ℤ) : ℚ) : ℝ)
    norm_num

theorem squareN1 : N1 exampleRun := by
  refine ⟨by change (0 : ℝ) < 3; norm_num, minimum_three, ?_⟩
  intro i _
  refine ⟨filtration_good i, ?_, ?_, ?_, rfl, funext (action_map i), ?_⟩
  · change 1 ≤ count i
    unfold count; split <;> decide
  · intro m hm he
    change m ≤ 1 at he
    have : m = 1 := by omega
    subst m
    change (0 : ℝ) ≤ 1 ∧ 1 ≤ Real.sqrt 2
    exact ⟨zero_le_one, by rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num⟩
  · intro m hm _
    change 1 < m at hm
    change Real.sqrt 2 < (filtration i).ν m
    simp only [filtration, if_neg (by omega : m ≠ 1)]
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  · intro hj
    exact absurd (show 1 ≤ 0 from hj) (by decide)

theorem unique_terms : N2 exampleRun := by
  intro i _ A B ha hb
  change A = (filtration i).F at ha
  change B = (filtration i).F at hb
  exact ha.trans hb.symm

theorem additive : E1 exampleRun := by
  intro i _
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro m hm
    change m < 1 at hm
    have : m = 0 := by omega
    subst m
    simp [exampleRun, level, filtration]
  · simp [exampleRun, level]

theorem quotient_bound : E23 exampleRun := by
  intro i _
  have hw : exampleRun.W i = ⊥ := by
    apply eq_bot_iff.mpr
    apply Submodule.span_le.mpr
    intro x hx
    have h : horizontal x ∈ (filtration i).F 1 := hx.2
    have h' : (filtration i).F 1 = vertical i := by simp [filtration]
    rw [h'] at h
    exact (Submodule.mem_bot ℝ).mpr (show x = 0 from h.2)
  refine fun _ => ⟨?_, Or.inr ⟨?_, ?_⟩⟩
  · change Module.finrank ℝ (exampleRun.W i) = 0 * (conductor i).totient
    rw [hw]
    simp
  · change (conductor i).totient = (0 + 1) * (conductor i).totient
    simp
  · change ((1 : ℝ) * nu (conductor i)) ^ (conductor i).totient ≤ 1
    rw [one_mul]
    exact pow_le_one₀ (nu_pos _).le (nu_le_one _)

theorem nu_four : nu 4 = 1 := by
  have h : nuSq 4 = nuSq 2 := by
    unfold nuSq
    rw [show (4 : ℕ).primeFactors = (2 : ℕ).primeFactors from Nat.primeFactors_pow 2
      (show (2 : ℕ) ≠ 0 by decide)]
  rw [nu, h, nuSq_two, Real.sqrt_one]

theorem j_four : Jleast (4 : ℚ) 4 = 1 :=
  ((theorem20_constants 4 (by norm_num) 4 (by norm_num)).2.2.2.2.1
    (by rw [nu_four]; norm_num)).1

theorem arithmetic : RadiusArithmetic exampleRun 4 := by
  intro _
  refine ⟨7/9, 9, ?_⟩
  rw [j_four, vJ_one, nu_four]
  norm_num [exampleRun]

theorem slices_four : Slices exampleRun (Jleast (4 : ℚ) 4) := by
  rw [j_four]
  refine ⟨one_pos, by norm_num [exampleRun], Real.sqrt_nonneg _, ?_, ?_, ?_, ?_⟩
  · norm_num [exampleRun, Real.sq_sqrt]
  · intro x hx
    constructor
    · change ‖horizontal x - shift‖ ^ 2 = ‖(0 : ℂ) - x‖ ^ 2 + 1 ^ 2
      rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
      simp [horizontal, shift]
    · intro i _
      have hneg : (-1 : ℂ) ∈ LinearMap.range (coord 1) :=
        ⟨![-1, 0], by simp [coord]⟩
      change horizontal x - shift ∈ slice i
      refine ⟨?_, ?_, ?_⟩
      · simpa [horizontal, shift] using (show x ∈ LinearMap.range (coord 3) from hx)
      · simpa [horizontal, shift] using hneg
      · simp [horizontal, shift]
  · rfl
  · intro i hi
    change i < 1 at hi
    have : i = 0 := by omega
    subst i
    change vertical 0 = vertical 1 ⊓ slice 0
    apply le_antisymm
    · intro x hx
      exact ⟨⟨⟨hx.1.1, hx.1.2.1, by simp⟩, hx.2⟩, hx.1⟩
    · intro x hx
      exact ⟨hx.2, hx.1.2⟩

theorem enumerated : Enumeration exampleRun := by
  intro x
  change x ∈ ({0} : Finset ℂ) ↔ x ∈ LinearMap.range (coord 3) ∧
    horizontal x - shift ∈ vertical 0 ∧ ‖horizontal x - shift‖ ≤ Real.sqrt 2
  rw [Finset.mem_singleton]
  constructor
  · rintro rfl
    have hs := (slices_four.2.2.2.2.1 0 (Submodule.zero_mem _))
    refine ⟨Submodule.zero_mem _, ⟨hs.2 0 (Nat.zero_le _), by simp [horizontal, shift]⟩, ?_⟩
    have he : ‖horizontal 0 - shift‖ ^ 2 = ‖(0 : ℂ) - 0‖ ^ 2 + 1 ^ 2 := hs.1
    rw [Real.le_sqrt (norm_nonneg _) (by norm_num), he]
    norm_num
  · rintro ⟨_, hx, _⟩
    have he : (horizontal x - shift) 0 = 0 := hx.2
    simpa [horizontal, shift] using he

def ledger : Ledger where
  setup := 2
  call := fun _ => ⟨⟨1, 8, 4, 4, 4, 2, 64⟩, 1, 1, 1⟩
  branches := 3
  perNode := 1
  finish := 1

/-- All the primitive hypotheses hold together on 3ℤ[i] at conductor four,
rank one, with three filtration calls and the singleton output {0}. -/
theorem theorem20_nonvacuous :
    let R := exampleRun
    let J := Jleast (4 : ℚ) 4
    N1 R ∧ N2 R ∧ E1 R ∧ E23 R ∧ RadiusArithmetic R 4 ∧ Slices R J ∧ Enumeration R ∧
    (∀ i, i < R.t+2 → BitEstimates 1 (dim 4 1) J 64 (ledger.call i).size) ∧
    ArithmeticCost ledger 1 (dim 4 1) J 64 R.t ∧
    GramSchmidtCost ledger 1 (dim 4 1) J R.t ∧
    FiltrationCost ledger 1 (dim 4 1) J R.t (factor true 1 4 1 J)
      4 (kstar 1 4 J) R.rankAt R.conductorAt ∧
    EnumerationCost ledger 1 (dim 4 1) J 64 R.lastRank ∧
    R.points = {0} ∧ R.t + 2 = 3 ∧ ledger.time R.t R.lastRank = 15 := by
  refine ⟨squareN1, unique_terms, additive, quotient_bound, arithmetic, slices_four,
    enumerated, ?_, ?_, ?_, ?_, ?_, rfl, rfl, ?_⟩
  · intro i _
    rw [j_four]
    change BitEstimates 1 4 1 64 ⟨1, 8, 4, 4, 4, 2, 64⟩
    unfold BitEstimates
    decide +kernel
  · rw [j_four]
    refine ⟨?_, ?_, ?_⟩
    · decide +kernel
    · decide +kernel
    · intro i _
      change 1 ≤ (1 + 4 + 1 + 64 : ℕ)^1
      decide
  · rw [j_four]
    intro i _
    change 1 ≤ (1 + 4 + 1 + 64 + 1 : ℕ)^1
    decide
  · rw [j_four]
    intro i _ _ _
    change 0 < factor true 1 4 1 1 * (1 + 4 + 1 + 64 : ℕ)^1
    have hf : 0 < factor true 1 4 1 1 := by
      change 1 ≤ 2 ^ (1 * (Nat.log 2 (m 1 4 1 1) + 1) ^ 2)
      exact Nat.one_le_two_pow
    exact Nat.mul_pos hf (show 0 < (1 + 4 + 1 + 64 : ℕ)^1 by decide)
  · rw [j_four]
    intro _
    constructor <;> decide +kernel
  · change 2 + (∑ _i ∈ Finset.range 3, (1+1+1 : ℕ)) + nodes 1 3 * 1 + 1 = 15
    simp [nodes]

end U12W.Square
