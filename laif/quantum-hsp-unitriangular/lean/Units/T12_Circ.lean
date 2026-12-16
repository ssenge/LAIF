import Mathlib
import Targets.QModel

/-!
# Permutation instructions, relocation and block extension of circuits

Instructions X, CNOT, Toffoli and oracle queries act on amplitude vectors by composing with an involution of
the basis states. A circuit made of them is a permutation of the basis states, and running it pulls back an
amplitude vector along the inverse permutation. A classical circuit on `n` qubits can be moved into a larger
register along an injective map of qubit positions, and a circuit on `n` qubits acts on `n + k` qubits whose
last `k` qubits are blank.
-/

namespace Targets
open scoped Classical

variable {n m l : ℕ}

/-- Instructions that act as a permutation of the basis states. -/
def Instr.IsPerm : Instr n m l → Prop
  | .x _ => True
  | .cnot _ _ => True
  | .ccx _ _ _ => True
  | .query _ _ => True
  | _ => False

/-- The effect of a permutation instruction on a basis state. -/
noncomputable def Instr.eff (O : Bits m → Bits l) : Instr n m l → Bits n → Bits n
  | .x i => fun b => Function.update b i (!b i)
  | .cnot i j => fun b => Function.update b j (xor (b j) (b i))
  | .ccx i j k => fun b => Function.update b k (xor (b k) (b i && b j))
  | .query inp out => fun b => xorInto out (O (fun a => b (inp a))) b
  | _ => fun b => b

theorem Instr.apply_perm (O : Bits m → Bits l) (i : Instr n m l) (hi : i.IsPerm) (ψ : Bits n → ℂ) :
    i.apply O ψ = fun b => ψ (i.eff O b) := by
  cases i <;> simp [Instr.IsPerm] at hi <;> rfl

/-- The effect of a list of instructions on a basis state. -/
noncomputable def effs (O : Bits m → Bits l) (L : Circ n m l) (b : Bits n) : Bits n :=
  L.foldl (fun b i => i.eff O b) b

theorem effs_append (O : Bits m → Bits l) (L₁ L₂ : Circ n m l) (b : Bits n) :
    effs O (L₁ ++ L₂) b = effs O L₂ (effs O L₁ b) := by
  simp [effs, List.foldl_append]

theorem effs_cons (O : Bits m → Bits l) (i : Instr n m l) (L : Circ n m l) (b : Bits n) :
    effs O (i :: L) b = effs O L (i.eff O b) := rfl

theorem run_cons (O : Bits m → Bits l) (i : Instr n m l) (L : Circ n m l) (ψ : Bits n → ℂ) :
    run O (i :: L) ψ = run O L (i.apply O ψ) := rfl

theorem run_append_circ (O : Bits m → Bits l) (L₁ L₂ : Circ n m l) (ψ : Bits n → ℂ) :
    run O (L₁ ++ L₂) ψ = run O L₂ (run O L₁ ψ) := by
  simp [run, List.foldl_append]

theorem run_perm (O : Bits m → Bits l) : ∀ (L : Circ n m l), (∀ i ∈ L, i.IsPerm) → ∀ ψ,
    run O L ψ = fun b => ψ (effs O L.reverse b)
  | [], _, ψ => by simp [run, effs]
  | i :: L, h, ψ => by
      have h1 : i.IsPerm := h i (by simp)
      have h2 : ∀ j ∈ L, j.IsPerm := fun j hj => h j (by simp [hj])
      rw [run_cons, run_perm O L h2, Instr.apply_perm O i h1]
      funext b
      simp [effs_append, effs_cons, List.reverse_cons]
      rfl

theorem Instr.eff_eff (O : Bits m → Bits l) (i : Instr n m l) (hi : i.IsPerm) (hw : i.WF)
    (b : Bits n) : i.eff O (i.eff O b) = b := by
  cases i with
  | x i =>
    funext q
    by_cases h : q = i <;> simp [Instr.eff, Function.update, h]
  | cnot i j =>
    have hij : i ≠ j := hw
    funext q
    by_cases h : q = j
    · subst h; simp [Instr.eff, Function.update, hij]
    · simp [Instr.eff, Function.update, h]
  | ccx i j k =>
    obtain ⟨h1, h2, h3⟩ := hw
    funext q
    by_cases h : q = k
    · subst h; simp [Instr.eff, Function.update, h2, h3]
    · simp [Instr.eff, Function.update, h]
  | query inp out =>
    obtain ⟨_, _, hd⟩ := hw
    funext q
    have : (fun a => (xorInto out (O fun a => b (inp a)) b) (inp a)) = fun a => b (inp a) := by
      funext a
      simp only [xorInto]
      have : ¬ ∃ j, out j = inp a ∧ (O fun a => b (inp a)) j = true :=
        fun ⟨j, hj, _⟩ => hd a j hj.symm
      simp [this]
    show xorInto out (O fun a => (xorInto out (O fun a => b (inp a)) b) (inp a))
      (xorInto out (O fun a => b (inp a)) b) q = b q
    rw [this]
    simp [xorInto]
  | h _ => exact hi.elim
  | t _ => exact hi.elim
  | ry _ _ => exact hi.elim
  | cry _ _ _ => exact hi.elim

theorem effs_rev_effs (O : Bits m → Bits l) : ∀ (L : Circ n m l),
    (∀ i ∈ L, i.IsPerm ∧ i.WF) → ∀ b, effs O L.reverse (effs O L b) = b
  | [], _, b => by simp [effs]
  | i :: L, h, b => by
      have h1 := h i (by simp)
      have h2 : ∀ j ∈ L, j.IsPerm ∧ j.WF := fun j hj => h j (by simp [hj])
      rw [effs_cons, List.reverse_cons, effs_append, effs_rev_effs O L h2]
      simp only [effs, List.foldl_cons, List.foldl_nil]
      exact Instr.eff_eff O i h1.1 h1.2 b

/-- A permutation circuit acts on basis states bijectively. -/
theorem effs_effs_rev (O : Bits m → Bits l) (L : Circ n m l) (h : ∀ i ∈ L, i.IsPerm ∧ i.WF)
    (b : Bits n) : effs O L (effs O L.reverse b) = b := by
  have := effs_rev_effs O L.reverse (fun i hi => h i (by simpa using hi)) b
  simpa using this

/-- The equivalence of basis states given by a permutation circuit. -/
noncomputable def permEquiv (O : Bits m → Bits l) (L : Circ n m l) (h : ∀ i ∈ L, i.IsPerm ∧ i.WF) :
    Bits n ≃ Bits n where
  toFun := effs O L
  invFun := effs O L.reverse
  left_inv b := effs_rev_effs O L h b
  right_inv b := effs_effs_rev O L h b

theorem run_perm_basis (O : Bits m → Bits l) (L : Circ n m l) (h : ∀ i ∈ L, i.IsPerm ∧ i.WF) (b : Bits n) :
    run O L (basis b) = basis (effs O L b) := by
  rw [run_perm O L (fun i hi => (h i hi).1)]
  funext c
  simp only [basis]
  have : effs O L.reverse c = b ↔ c = effs O L b := by
    constructor
    · intro hc; rw [← hc, effs_effs_rev O L h]
    · intro hc; rw [hc, effs_rev_effs O L h]
  by_cases hc : c = effs O L b
  · rw [if_pos (this.mpr hc), if_pos hc]
  · rw [if_neg (mt this.mp hc), if_neg hc]

/-! ### Classical gates and relocation -/

/-- The classical gates X, CNOT and Toffoli on `n` qubits. -/
inductive CG (n : ℕ)
  | x (i : Fin n)
  | cnot (i j : Fin n)
  | ccx (i j k : Fin n)

/-- A classical gate as an instruction. -/
def CG.toI : CG n → Instr n m l
  | .x i => .x i
  | .cnot i j => .cnot i j
  | .ccx i j k => .ccx i j k

/-- Effect of a classical gate. -/
def CG.eff : CG n → Bits n → Bits n
  | .x i => fun b => Function.update b i (!b i)
  | .cnot i j => fun b => Function.update b j (xor (b j) (b i))
  | .ccx i j k => fun b => Function.update b k (xor (b k) (b i && b j))

/-- Move a gate along a map of qubit positions. -/
def CG.map {N : ℕ} (e : Fin n → Fin N) : CG n → CG N
  | .x i => .x (e i)
  | .cnot i j => .cnot (e i) (e j)
  | .ccx i j k => .ccx (e i) (e j) (e k)

/-- Effect of a list of classical gates. -/
def effC (cs : List (CG n)) (b : Bits n) : Bits n := cs.foldl (fun b c => c.eff b) b

theorem CG.toI_isPerm (c : CG n) : (c.toI : Instr n m l).IsPerm := by cases c <;> trivial

theorem CG.eff_toI (O : Bits m → Bits l) (c : CG n) : (c.toI : Instr n m l).eff O = c.eff := by
  cases c <;> rfl

theorem effs_map_toI (O : Bits m → Bits l) (cs : List (CG n)) (b : Bits n) :
    effs O (cs.map (CG.toI : CG n → Instr n m l)) b = effC cs b := by
  induction cs generalizing b with
  | nil => rfl
  | cons c cs ih => simp [effs_cons, effC, CG.eff_toI] at *; exact ih _

/-- Well-formedness of a classical gate. -/
def CG.WF : CG n → Prop
  | .x _ => True
  | .cnot i j => i ≠ j
  | .ccx i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k

theorem CG.wf_toI (c : CG n) : (c.toI : Instr n m l).WF ↔ c.WF := by cases c <;> rfl

theorem CG.wf_map {N : ℕ} (e : Fin n → Fin N) (he : Function.Injective e) (c : CG n) (h : c.WF) :
    (c.map e).WF := by
  cases c with
  | x i => trivial
  | cnot i j => exact fun h' => h (he h')
  | ccx i j k => exact ⟨fun h' => h.1 (he h'), fun h' => h.2.1 (he h'), fun h' => h.2.2 (he h')⟩

/-- Instructions that are classical gates. -/
def Instr.IsGate : Instr n m l → Prop
  | .x _ => True
  | .cnot _ _ => True
  | .ccx _ _ _ => True
  | _ => False

theorem exists_CG (L : Circ n m l) (h : ∀ i ∈ L, i.IsGate) :
    ∃ cs : List (CG n), L = cs.map CG.toI := by
  induction L with
  | nil => exact ⟨[], rfl⟩
  | cons i L ih =>
    obtain ⟨cs, hcs⟩ := ih (fun j hj => h j (by simp [hj]))
    have hi := h i (by simp)
    cases i with
    | x i => exact ⟨.x i :: cs, by simp [hcs, CG.toI]⟩
    | cnot i j => exact ⟨.cnot i j :: cs, by simp [hcs, CG.toI]⟩
    | ccx i j k => exact ⟨.ccx i j k :: cs, by simp [hcs, CG.toI]⟩
    | h _ => exact hi.elim
    | t _ => exact hi.elim
    | ry _ _ => exact hi.elim
    | cry _ _ _ => exact hi.elim
    | query _ _ => exact hi.elim

theorem CG.eff_map {N : ℕ} (e : Fin n → Fin N) (he : Function.Injective e) (c : CG n) (b : Bits N) :
    ((c.map e).eff b ∘ e = c.eff (b ∘ e)) ∧ ∀ q, q ∉ Set.range e → (c.map e).eff b q = b q := by
  have key : ∀ (i : Fin n) (v : Bool), Function.update b (e i) v ∘ e = Function.update (b ∘ e) i v :=
    fun i v => Function.update_comp_eq_of_injective b he i v
  have key2 : ∀ (i : Fin n) (v : Bool) (q : Fin N), q ∉ Set.range e → Function.update b (e i) v q = b q :=
    fun i v q hq => Function.update_of_ne (fun h => hq ⟨i, h.symm⟩) _ _
  cases c with
  | x i =>
    refine ⟨?_, fun q hq => key2 _ _ q hq⟩
    simp only [CG.map, CG.eff, key]; rfl
  | cnot i j =>
    refine ⟨?_, fun q hq => key2 _ _ q hq⟩
    simp only [CG.map, CG.eff, key]; rfl
  | ccx i j k =>
    refine ⟨?_, fun q hq => key2 _ _ q hq⟩
    simp only [CG.map, CG.eff, key]; rfl

theorem effC_map {N : ℕ} (e : Fin n → Fin N) (he : Function.Injective e) (cs : List (CG n)) :
    ∀ b : Bits N, (effC (cs.map (CG.map e)) b ∘ e = effC cs (b ∘ e)) ∧
      ∀ q, q ∉ Set.range e → effC (cs.map (CG.map e)) b q = b q := by
  induction cs with
  | nil => intro b; exact ⟨rfl, fun _ _ => rfl⟩
  | cons c cs ih =>
    intro b
    obtain ⟨h1, h2⟩ := CG.eff_map e he c b
    obtain ⟨h3, h4⟩ := ih ((c.map e).eff b)
    refine ⟨?_, fun q hq => ?_⟩
    · simp only [List.map_cons, effC, List.foldl_cons] at *
      rw [h3, h1]
    · simp only [List.map_cons, effC, List.foldl_cons] at *
      rw [h4 q hq, h2 q hq]

theorem effC_wf_perm {N : ℕ} (cs : List (CG N)) (h : ∀ c ∈ cs, c.WF) :
    ∀ i ∈ cs.map (CG.toI : CG N → Instr N m l), i.IsPerm ∧ i.WF := by
  intro i hi
  obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hi
  exact ⟨CG.toI_isPerm c, (CG.wf_toI c).mpr (h c hc)⟩

/-- A classical circuit that computes `F` acts on a basis state with clean ancillas by xoring `F` of the input. -/
theorem computes_effs {a k : ℕ} (L : Circ n 0 0) (hL : ∀ i ∈ L, i.IsPerm ∧ i.WF)
    (inp : Fin a → Fin n) (out : Fin k → Fin n) (F : Bits a → Bits k)
    (h : Computes noOracle L inp out F) (b : Bits n)
    (hb : ∀ q, (∀ j, inp j ≠ q) → (∀ j, out j ≠ q) → b q = false) :
    effs noOracle L b = xorInto out (F (readReg inp b)) b := by
  have h1 := h b hb
  rw [run_perm noOracle L (fun i hi => (hL i hi).1)] at h1
  have h2 := congrFun h1 (xorInto out (F (readReg inp b)) b)
  have h3 : effs noOracle L.reverse (xorInto out (F (readReg inp b)) b) = b := by
    by_contra hh
    simp [basis, hh] at h2
  have h4 := congrArg (effs noOracle L) h3
  rw [effs_effs_rev noOracle L hL] at h4
  exact h4.symm

/-! ### Blank extension -/

/-- The last `k` qubits of `n + k` qubits are zero. -/
def Blank (k : ℕ) {n : ℕ} (b : Bits (n + k)) : Prop := ∀ j : Fin k, b (Fin.natAdd n j) = false

/-- The first `n` qubits of a basis state on `n + k` qubits. -/
def restr (k : ℕ) {n : ℕ} (b : Bits (n + k)) : Bits n := fun q => b (Fin.castAdd k q)

/-- A basis state on `n` qubits followed by `k` zero qubits. -/
def joinZ (k : ℕ) {n : ℕ} (c : Bits n) : Bits (n + k) :=
  Fin.addCases (motive := fun _ => Bool) c (fun _ => false)

/-- An amplitude vector on `n` qubits, extended by `k` qubits in the zero state. -/
noncomputable def extZ (k : ℕ) {n : ℕ} (ψ : Bits n → ℂ) : Bits (n + k) → ℂ :=
  fun b => if Blank k b then ψ (restr k b) else 0

theorem joinZ_cast (k : ℕ) {n : ℕ} (c : Bits n) (q : Fin n) : joinZ k c (Fin.castAdd k q) = c q := by
  simp [joinZ]

theorem joinZ_nat (k : ℕ) {n : ℕ} (c : Bits n) (j : Fin k) : joinZ k c (Fin.natAdd n j) = false := by
  simp [joinZ]

theorem blank_joinZ (k : ℕ) {n : ℕ} (c : Bits n) : Blank k (joinZ k c) := fun j => joinZ_nat k c j

theorem restr_joinZ (k : ℕ) {n : ℕ} (c : Bits n) : restr k (joinZ k c) = c := by
  funext q; exact joinZ_cast k c q

theorem joinZ_restr (k : ℕ) {n : ℕ} (b : Bits (n + k)) (hb : Blank k b) : joinZ k (restr k b) = b := by
  funext q
  refine Fin.addCases (fun i => ?_) (fun j => ?_) q
  · exact joinZ_cast k _ i
  · rw [joinZ_nat]; exact (hb j).symm

theorem joinZ_injective (k : ℕ) {n : ℕ} : Function.Injective (joinZ (n := n) k) := by
  intro c d h
  rw [← restr_joinZ k c, h, restr_joinZ]

/-- The state on `n + k` qubits with a blank tail is the extension of a state on `n` qubits. -/
theorem ext_basis_zero (k : ℕ) {n : ℕ} :
    extZ k (basis (fun _ : Fin n => false)) = basis (fun _ : Fin (n + k) => false) := by
  funext b
  simp only [extZ, basis]
  by_cases hb : Blank k b
  · rw [if_pos hb]
    by_cases h0 : restr k b = fun _ => false
    · rw [if_pos h0, if_pos]
      funext q
      refine Fin.addCases (fun i => ?_) (fun j => ?_) q
      · exact congrFun h0 i
      · exact hb j
    · rw [if_neg h0, if_neg]
      intro h; apply h0; funext q; rw [h]; rfl
  · rw [if_neg hb, if_neg]
    intro h; apply hb; intro j; rw [h]

/-- Sums over `n + k` qubits of a quantity supported on blank tails. -/
theorem sum_ext (k : ℕ) {n : ℕ} (ψ : Bits n → ℂ) (g : Bits (n + k) → ℝ) :
    ∑ b : Bits (n + k), ‖extZ k ψ b‖ ^ 2 * g b = ∑ c : Bits n, ‖ψ c‖ ^ 2 * g (joinZ k c) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (joinZ (n := n) k)))]
  · rw [Finset.sum_image (fun x _ y _ h => joinZ_injective k h)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [extZ, blank_joinZ, restr_joinZ]
  · intro b _ hb
    have : ¬ Blank k b := fun h => hb (Finset.mem_image.mpr ⟨restr k b, Finset.mem_univ _, joinZ_restr k b h⟩)
    simp [extZ, this]

/-- Instruction on `n` qubits moved to the first `n` of `n + k` qubits. -/
def Instr.lift (k : ℕ) : Instr n m l → Instr (n + k) m l
  | .x i => .x (Fin.castAdd k i)
  | .h i => .h (Fin.castAdd k i)
  | .t i => .t (Fin.castAdd k i)
  | .cnot i j => .cnot (Fin.castAdd k i) (Fin.castAdd k j)
  | .ccx i j q => .ccx (Fin.castAdd k i) (Fin.castAdd k j) (Fin.castAdd k q)
  | .ry i θ => .ry (Fin.castAdd k i) θ
  | .cry c i θ => .cry (Fin.castAdd k c) (Fin.castAdd k i) θ
  | .query inp out => .query (fun a => Fin.castAdd k (inp a)) (fun j => Fin.castAdd k (out j))

theorem Instr.lift_wf (k : ℕ) (i : Instr n m l) (h : i.WF) : (i.lift k).WF := by
  have hc : Function.Injective (Fin.castAdd (n := n) k) := Fin.castAdd_injective n k
  cases i with
  | x _ => trivial
  | h _ => trivial
  | t _ => trivial
  | cnot i j => exact fun h' => h (hc h')
  | ccx i j q => exact ⟨fun h' => h.1 (hc h'), fun h' => h.2.1 (hc h'), fun h' => h.2.2 (hc h')⟩
  | ry _ _ => trivial
  | cry c i _ => exact fun h' => h (hc h')
  | query inp out =>
    obtain ⟨h1, h2, h3⟩ := h
    exact ⟨fun a b hab => h1 (hc hab), fun a b hab => h2 (hc hab), fun a j h' => h3 a j (hc h')⟩

theorem Instr.lift_isQuery (k : ℕ) (i : Instr n m l) : (i.lift k).isQuery = i.isQuery := by
  cases i <;> rfl

theorem natAdd_ne_castAdd (k : ℕ) {n : ℕ} (i : Fin n) (j : Fin k) :
    Fin.natAdd n j ≠ Fin.castAdd k i := by
  intro h
  have := congrArg Fin.val h
  simp at this
  omega

theorem ext_update (k : ℕ) {n : ℕ} (ψ : Bits n → ℂ) (b : Bits (n + k)) (i : Fin n) (v : Bool) :
    extZ k ψ (Function.update b (Fin.castAdd k i) v) = extZ k (fun c => ψ (Function.update c i v)) b := by
  have hb : Blank k (Function.update b (Fin.castAdd k i) v) ↔ Blank k b := by
    unfold Blank
    refine forall_congr' fun j => ?_
    rw [Function.update_of_ne (natAdd_ne_castAdd k i j)]
  have hr : restr k (Function.update b (Fin.castAdd k i) v) = Function.update (restr k b) i v := by
    funext q
    by_cases h : q = i
    · subst h; simp [restr]
    · simp [restr, Function.update, h, (Fin.castAdd_injective n k).ne h]
  simp only [extZ]
  by_cases h : Blank k b
  · rw [if_pos (hb.mpr h), if_pos h, hr]
  · rw [if_neg (mt hb.mp h), if_neg h]

theorem ext_xor (k : ℕ) {n : ℕ} {l : ℕ} (ψ : Bits n → ℂ) (b : Bits (n + k)) (out : Fin l → Fin n)
    (v : Bits l) :
    extZ k ψ (xorInto (fun j => Fin.castAdd k (out j)) v b) =
      extZ k (fun c => ψ (xorInto out v c)) b := by
  have hb : Blank k (xorInto (fun j => Fin.castAdd k (out j)) v b) ↔ Blank k b := by
    unfold Blank
    refine forall_congr' fun j => ?_
    have : ¬ ∃ j', Fin.castAdd k (out j') = Fin.natAdd n j ∧ v j' = true := fun ⟨j', h, _⟩ =>
      natAdd_ne_castAdd k (out j') j h.symm
    simp [xorInto, this]
  have hr : restr k (xorInto (fun j => Fin.castAdd k (out j)) v b) = xorInto out v (restr k b) := by
    funext q
    simp [restr, xorInto, Fin.ext_iff]
  simp only [extZ]
  by_cases h : Blank k b
  · rw [if_pos (hb.mpr h), if_pos h, hr]
  · rw [if_neg (mt hb.mp h), if_neg h]

theorem Instr.apply_lift (k : ℕ) (O : Bits m → Bits l) (i : Instr n m l) (ψ : Bits n → ℂ) :
    (i.lift k).apply O (extZ k ψ) = extZ k (i.apply O ψ) := by
  funext b
  by_cases hb : Blank k b
  · cases i with
    | query inp out =>
      simp only [Instr.lift, Instr.apply, ext_xor]
      simp [extZ, hb, restr]
    | h i =>
      simp only [Instr.lift, Instr.apply, ext_update]
      simp [extZ, hb, restr]
      by_cases hh : b (Fin.castAdd k i) = true <;> simp [hh]
    | _ =>
      simp only [Instr.lift, Instr.apply, ext_update]
      simp [extZ, hb, restr]
  · cases i with
    | query inp out =>
      simp only [Instr.lift, Instr.apply, ext_xor]
      simp [extZ, hb]
    | _ =>
      simp only [Instr.lift, Instr.apply, ext_update]
      simp [extZ, hb]

end Targets
