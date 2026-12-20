import Mathlib
import U03M3_Reg

/-!
# The classical reversible glue of the circuit-model proof

`MulModCirc c` is the classical statement that the product of two `ℓ`-bit numbers modulo `p` is computed reversibly
by a circuit of size `O(ℓ²)`: schoolbook multiplication simulated reversibly. Everything else is proved from it.
-/

namespace U03M3
open Targets UnitriHSP
open scoped Classical

/-- The product modulo `p` of two `ℓ`-bit numbers, `ℓ = wid p`, for all `2 ^ ℓ` values of each input, is computed
into a clean register by a Toffoli circuit of size `O(ℓ²)` with clean ancillas. This is the classical schoolbook
multiplication of two `ℓ`-bit numbers with a reduction modulo `p` (Knuth, The Art of Computer Programming, vol. 2,
4.3.1), simulated reversibly (Nielsen and Chuang, 3.2.5); this is the cited classic. The constant `c` is absolute. -/
def MulModCirc (c : ℕ) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∃ (n : ℕ) (cs : List (CG n)) (x y z : Fin (wid p) → Fin n),
    (∀ g ∈ cs, g.WF) ∧ Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
    (∀ i j, x i ≠ y j ∧ x i ≠ z j ∧ y i ≠ z j) ∧ n ≤ c * wid p ^ 2 + c ∧ cs.length ≤ c * wid p ^ 2 + c ∧
    Computes noOracle (cs.map CG.toI) (Fin.append x y) z
      (fun v => toBitsNat (wid p) ((natOfBits (fun j => v (Fin.castAdd _ j)) *
        natOfBits (fun j => v (Fin.natAdd _ j))) % p))

theorem append_injective {a b n : ℕ} {x : Fin a → Fin n} {y : Fin b → Fin n} (hx : Function.Injective x)
    (hy : Function.Injective y) (hd : ∀ i j, x i ≠ y j) : Function.Injective (Fin.append x y) := by
  intro i j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> refine Fin.addCases (fun j => ?_) (fun j => ?_) j <;>
    intro h <;> simp only [Fin.append_left, Fin.append_right] at h
  · rw [hx h]
  · exact absurd h (hd _ _)
  · exact absurd h.symm (hd _ _)
  · rw [hy h]

theorem mulLC {c : ℕ} (hc : MulModCirc c) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    LC (c * wid p ^ 2 + c + wid p + 1) 1 (mulFn p) := by
  obtain ⟨n, cs, x, y, z, hwf, hx, hy, hz, hd, hn, hl, hcomp⟩ := hc p hp
  have h := Cap.of_computes (F := fun v : Bits (wid p + wid p) => toBitsNat (wid p)
      ((natOfBits (fun j => v (Fin.castAdd _ j)) * natOfBits (fun j => v (Fin.natAdd _ j))) % p))
    cs (Fin.append x y) z hwf (append_injective hx hy (fun i j => (hd i j).1)) hz
    (by
      intro i j
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · simp only [Fin.append_left]; exact (hd i j).2.1
      · simp only [Fin.append_right]; exact (hd i j).2.2) hn hl hcomp
  have h2 := h.reindex finSumFinEquiv.symm (Equiv.refl (Fin (wid p)))
  refine (h2.mono (by linarith) (by linarith)).congr ?_
  funext v k
  have e1 : (fun j : Fin (wid p) => (v ∘ finSumFinEquiv.symm) (Fin.castAdd (wid p) j)) = v ∘ Sum.inl := by
    funext j; simp only [Function.comp_apply, finSumFinEquiv_symm_apply_castAdd]
  have e2 : (fun j : Fin (wid p) => (v ∘ finSumFinEquiv.symm) (Fin.natAdd (wid p) j)) = v ∘ Sum.inr := by
    funext j; simp only [Function.comp_apply, finSumFinEquiv_symm_apply_natAdd]
  simp only [Function.comp, Equiv.refl_symm, Equiv.refl_apply]
  show toBitsNat (wid p) ((natOfBits (fun j : Fin (wid p) => (v ∘ finSumFinEquiv.symm) (Fin.castAdd (wid p) j)) *
    natOfBits (fun j : Fin (wid p) => (v ∘ finSumFinEquiv.symm) (Fin.natAdd (wid p) j))) % p) k = mulFn p v k
  rw [e1, e2, toBitsNat_mulmod]; rfl

/-! ### The twist circuit -/

section Twist
variable (p : ℕ) [Fact p.Prime]

/-- Inputs of the twist: the ratio and six limbs. -/
abbrev ITw (p : ℕ) [Fact p.Prime] := Fin (wid p) ⊕ (Fin 6 × Fin (wid p))

/-- The register holding `1`. -/
def onesB : Fin (wid p) → Bool := toBitsNat (wid p) 1
/-- The zero register. -/
def zerosB : Fin (wid p) → Bool := fun _ => false

theorem wid_pos (hp : 5 ≤ p) : 1 ≤ wid p := by
  have : 0 < wid p := Nat.size_pos.mpr (by omega)
  omega

theorem lmb_onesB (hp : 5 ≤ p) : lmb p (onesB p) = 1 := by
  unfold lmb onesB
  rw [natOfBits_toBitsNat, Nat.mod_eq_of_lt]
  · simp
  · have := wid_pos p hp
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ wid p := Nat.pow_le_pow_right (by norm_num) this

theorem lmb_zerosB : lmb p (zerosB p) = 0 := lmb_zero _

/-- Sources of the registers of the twist program. -/
def srcTw : Fin 14 → (Fin (wid p) → ITw p) ⊕ (Fin (wid p) → Bool) := fun u =>
  if u.val = 0 then Sum.inl (fun k => Sum.inl k)
  else if h : u.val ≤ 6 then Sum.inl (fun k => Sum.inr (⟨u.val - 1, by omega⟩, k))
  else if u.val = 7 then Sum.inr (onesB p) else Sum.inr (zerosB p)

/-- The six multiplications of the twist. -/
def progTw : List (Fin 14 × Fin 14 × Fin 14) :=
  [(8, 1, 7), (9, 2, 7), (10, 3, 0), (11, 4, 7), (12, 5, 0), (13, 6, 0)]

/-- Read out the six result registers. -/
def outTw : Fin 6 × Fin (wid p) → Fin 14 × Fin (wid p) := fun sk => (⟨8 + sk.1.val, by omega⟩, sk.2)

/-- The function computed by the twist program. -/
def twFn : (ITw p → Bool) → (Fin 6 × Fin (wid p) → Bool) :=
  fun v => runF p 14 progTw (initF 14 (wid p) (srcTw p) v) ∘ outTw p

theorem init_reg0 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 0 = fun k => v (Sum.inl k) := by
  funext k; rfl
theorem init_reg1 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 1 = fun k => v (Sum.inr (0, k)) := by
  funext k; rfl
theorem init_reg2 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 2 = fun k => v (Sum.inr (1, k)) := by
  funext k; rfl
theorem init_reg3 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 3 = fun k => v (Sum.inr (2, k)) := by
  funext k; rfl
theorem init_reg4 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 4 = fun k => v (Sum.inr (3, k)) := by
  funext k; rfl
theorem init_reg5 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 5 = fun k => v (Sum.inr (4, k)) := by
  funext k; rfl
theorem init_reg6 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 6 = fun k => v (Sum.inr (5, k)) := by
  funext k; rfl
theorem init_reg7 (v : ITw p → Bool) : reg (initF 14 (wid p) (srcTw p) v) 7 = onesB p := by
  funext k; rfl

theorem twFn_eq (hp : 5 ≤ p) (v : ITw p → Bool) :
    twFn p v = E6 (twist (lmb p (v ∘ Sum.inl)) (G6 (fun sk => v (Sum.inr sk)))) := by
  have h1 := lmb_onesB p hp
  funext ⟨s, k⟩
  fin_cases s <;> simp [twFn, outTw, progTw, runF, stepF, init_reg0, init_reg1, init_reg2, init_reg3,
    init_reg4, init_reg5, init_reg6, init_reg7, E6, coords, twist, G6, mulC, h1, toBitsZ, Function.comp,
    lmb_toBitsZ] <;> simp [setReg] <;> rfl

/-- Size constant of the twist circuit. -/
def KTW : ℕ := 27 + 2 * initK 7 14 + (34 + 2 * runK 14 1 6 + 40)

theorem twFn_lc {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) :
    LC (c * wid p ^ 2 + c + wid p + 1) KTW (twFn p) := by
  set B := c * wid p ^ 2 + c + wid p + 1 with hB
  have hM := mulLC hc p hp
  have hℓ : wid p ≤ B := by omega
  have hI : LC B (initK 7 14) (initF 14 (wid p) (srcTw p) : (ITw p → Bool) → Ctx 14 (wid p)) :=
    LC.init 7 (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) hℓ _
  have hR : LC B (runK 14 1 progTw.length) (runF p 14 progTw) := LC.run hM hℓ progTw
  have hO : LC B (2 * 20) (fun (w : Ctx 14 (wid p)) => w ∘ outTw p) :=
    LC.wire (outTw p) 20 (by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith)
  have h1 := LC.comp hR hO 34 (by simp only [Fintype.card_prod, Fintype.card_fin]; nlinarith)
  have h2 := LC.comp hI h1 27 (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith)
  exact h2.congr rfl

end Twist

/-! ### Splitting registers -/

theorem Cap.computes_split {a b k n L : ℕ} {F : Bits (a + b) → Bits k}
    (h : Cap (ι := Fin (a + b)) (κ := Fin k) F n L) :
    ∃ (m : ℕ) (cs : List (CG m)) (x : Fin a → Fin m) (y : Fin b → Fin m) (z : Fin k → Fin m),
      (∀ g ∈ cs, g.WF) ∧ Function.Injective x ∧ Function.Injective y ∧ Function.Injective z ∧
      (∀ i j, x i ≠ y j) ∧ (∀ i j, x i ≠ z j) ∧ (∀ i j, y i ≠ z j) ∧ m ≤ n ∧ cs.length ≤ L ∧
      Computes noOracle (cs.map CG.toI) (Fin.append x y) z F := by
  obtain ⟨m, cs, inp, out, h1, h2, h3, h4, h5, h6, h7⟩ := Cap.computes h
  have hsplit : Fin.append (fun j => inp (Fin.castAdd b j)) (fun j => inp (Fin.natAdd a j)) = inp := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  refine ⟨m, cs, fun j => inp (Fin.castAdd b j), fun j => inp (Fin.natAdd a j), out, h1,
    fun i j h => Fin.castAdd_injective _ _ (h2 h), fun i j h => Fin.natAdd_injective _ _ (h2 h), h3,
    fun i j => h2.ne (by
      intro h; have := congrArg Fin.val h; simp at this; have := i.2; omega),
    fun i j => h4 _ _, fun i j => h4 _ _, h5, h6, ?_⟩
  rw [hsplit]; exact h7

theorem Cap.computes_split3 {a b d k n L : ℕ} {F : Bits (a + b + d) → Bits k}
    (h : Cap (ι := Fin (a + b + d)) (κ := Fin k) F n L) :
    ∃ (m : ℕ) (cs : List (CG m)) (x : Fin a → Fin m) (y : Fin b → Fin m) (w : Fin d → Fin m)
      (z : Fin k → Fin m),
      (∀ g ∈ cs, g.WF) ∧ Function.Injective x ∧ Function.Injective y ∧ Function.Injective w ∧
      Function.Injective z ∧ (∀ i j, x i ≠ y j) ∧ (∀ i j, x i ≠ w j) ∧ (∀ i j, y i ≠ w j) ∧
      (∀ i j, x i ≠ z j) ∧ (∀ i j, y i ≠ z j) ∧ (∀ i j, w i ≠ z j) ∧ m ≤ n ∧ cs.length ≤ L ∧
      Computes noOracle (cs.map CG.toI) (Fin.append (Fin.append x y) w) z F := by
  obtain ⟨m, cs, x', w, z, h1, hx', hw, hz, d1, d2, d3, h5, h6, h7⟩ := Cap.computes_split h
  have hsplit : Fin.append (fun j => x' (Fin.castAdd b j)) (fun j => x' (Fin.natAdd a j)) = x' := by
    funext i; refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · rw [Fin.append_left]
    · rw [Fin.append_right]
  have hne : ∀ (i : Fin a) (j : Fin b), (Fin.castAdd b i : Fin (a + b)) ≠ Fin.natAdd a j := fun i j h => by
    have := congrArg Fin.val h; simp at this; have := i.2; omega
  refine ⟨m, cs, fun j => x' (Fin.castAdd b j), fun j => x' (Fin.natAdd a j), w, z, h1,
    fun i j h => Fin.castAdd_injective _ _ (hx' h), fun i j h => Fin.natAdd_injective _ _ (hx' h), hw, hz,
    fun i j => hx'.ne (hne i j), fun i j => d1 _ _, fun i j => d1 _ _, fun i j => d2 _ _, fun i j => d2 _ _, d3,
    h5, h6, ?_⟩
  rw [hsplit]; exact h7


/-- Size bound of the twist circuit. -/
def twC (c : ℕ) : ℕ := KTW * (c + 1)

theorem wid_le_sq (p : ℕ) : wid p ≤ wid p ^ 2 := by
  rcases Nat.eq_zero_or_pos (wid p) with h | h
  · rw [h]; simp
  · nlinarith

theorem twFn_cap {c : ℕ} (hc : MulModCirc c) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Cap (ι := Fin (wid p + 6 * wid p)) (κ := Fin (6 * wid p))
      (fun v => encodeU (twist (natOfBits (fun j => v (Fin.castAdd _ j)) : ZMod p)
        (decodeU p (getBit (fun j => v (Fin.natAdd _ j)))))) (twC c * wid p ^ 2 + twC c)
        (twC c * wid p ^ 2 + twC c) := by
  have h := twFn_lc p hc hp
  let e : ITw p ≃ Fin (wid p + 6 * wid p) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  have h2 := Cap.reindex e finProdFinEquiv h
  have hl := wid_le_sq p
  have hb : KTW * (c * wid p ^ 2 + c + wid p + 1) ≤ twC c * wid p ^ 2 + twC c := by
    unfold twC; nlinarith [Nat.zero_le KTW]
  refine (h2.mono hb hb).congr ?_
  funext v k
  obtain ⟨jk, rfl⟩ := finProdFinEquiv.surjective k
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  rw [twFn_eq p hp, encodeU_eq_E6, decodeU_eq_G6]
  congr 2

/-- The twist of a generator by a ratio, computed by a Toffoli circuit with clean ancillas: the ratio is an `ℓ`-bit
string and the generator is six `ℓ`-bit limbs, each reduced modulo `p`; the output is the encoding of the twisted
generator. The size is `O(ℓ²)` with the constant depending only on the constant of `MulModCirc`, which is the classical
schoolbook multiplication of two `ℓ`-bit numbers reduced modulo `p`, simulated reversibly; it is taken as a hypothesis. -/
theorem twistCirc {c : ℕ} (hc : MulModCirc c) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ (n : ℕ) (cs : List (CG n)) (rr : Fin (wid p) → Fin n) (gin gout : Fin (6 * wid p) → Fin n),
      (∀ g ∈ cs, g.WF) ∧ Function.Injective rr ∧ Function.Injective gin ∧ Function.Injective gout ∧
      (∀ i j, rr i ≠ gin j) ∧ (∀ i j, rr i ≠ gout j) ∧ (∀ i j, gin i ≠ gout j) ∧
      cs.length ≤ twC c * wid p ^ 2 + twC c ∧ n ≤ twC c * wid p ^ 2 + twC c ∧
      Computes noOracle (cs.map CG.toI) (Fin.append rr gin) gout
        (fun v => encodeU (twist (natOfBits (fun j => v (Fin.castAdd _ j)) : ZMod p)
          (decodeU p (getBit (fun j => v (Fin.natAdd _ j)))))) := by
  obtain ⟨m, cs, rr, gin, gout, h1, h2, h3, h4, d1, d2, d3, hm, hl, hc'⟩ :=
    Cap.computes_split (twFn_cap hc p hp)
  exact ⟨m, cs, rr, gin, gout, h1, h2, h3, h4, d1, d2, d3, hl, hm, hc'⟩


/-! ### The acceptance circuit -/

section Accept
variable (p : ℕ) [Fact p.Prime]

/-- Inputs of the acceptance bit: the ratio, the six limbs of a generator and the six limbs of the known element. -/
abbrev IAcc (p : ℕ) [Fact p.Prime] := (Fin (wid p) ⊕ (Fin 6 × Fin (wid p))) ⊕ (Fin 6 × Fin (wid p))

/-- Registers: `0` ratio, `1..6` generator limbs, `7..12` known limbs, `13` one, the rest zero. -/
def srcAcc : Fin 32 → (Fin (wid p) → IAcc p) ⊕ (Fin (wid p) → Bool) := fun u =>
  if u.val = 0 then Sum.inl (fun k => Sum.inl (Sum.inl k))
  else if h : u.val ≤ 6 then Sum.inl (fun k => Sum.inl (Sum.inr (⟨u.val - 1, by omega⟩, k)))
  else if h : u.val ≤ 12 then Sum.inl (fun k => Sum.inr (⟨u.val - 7, by omega⟩, k))
  else if u.val = 13 then Sum.inr (onesB p) else Sum.inr (zerosB p)

/-- The twelve multiplications of the acceptance test. -/
def progAcc : List (Fin 32 × Fin 32 × Fin 32) :=
  [(15, 1, 13), (16, 2, 13), (17, 3, 0), (18, 4, 13), (19, 5, 0), (20, 6, 0),
   (21, 10, 13), (22, 11, 13), (23, 12, 13), (24, 0, 13), (25, 0, 15),
   (26, 18, 22), (27, 19, 21), (28, 18, 23), (29, 20, 21), (30, 19, 23), (31, 20, 22)]

/-- Disjunction. -/
def orF (a b : Fm 32) : Fm 32 := .neg (.and (.neg a) (.neg b))

/-- The known element has zero last three limbs. -/
def hzF : Fm 32 := .and (.eqa 21 14) (.and (.eqa 22 14) (.eqa 23 14))
/-- The twisted element has zero last three limbs. -/
def xzF : Fm 32 := .and (.eqa 18 14) (.and (.eqa 19 14) (.eqa 20 14))
/-- Membership of the twisted element in the known line, as a formula. -/
def knownF : Fm 32 :=
  .and (.eqa 15 14) (.and (.eqa 16 14) (.and (.eqa 17 14) (.and (.eqa 26 27) (.and (.eqa 28 29)
    (.and (.eqa 30 31) (orF (.neg hzF) xzF))))))
/-- The formula of the acceptance test. -/
def accFm : Fm 32 := .and (.neg (.eqa 24 14)) (.and (.eqa 17 25) (.neg knownF))

/-- The function computed by the acceptance program. -/
noncomputable def accFn : (IAcc p → Bool) → (Unit → Bool) :=
  fun v _ => accFm.eval (runF p 32 progAcc (initF 32 (wid p) (srcAcc p) v))

/-- Propositional meaning of a formula. -/
def Fm.sem {W ℓ : ℕ} : Fm W → Ctx W ℓ → Prop
  | .eqa a b, v => reg v a = reg v b
  | .neg f, v => ¬ f.sem v
  | .and f g, v => f.sem v ∧ g.sem v

theorem Fm.eval_iff {W ℓ : ℕ} (f : Fm W) (v : Ctx W ℓ) : f.eval v = true ↔ f.sem v := by
  induction f with
  | eqa a b => simp [Fm.eval, Fm.sem]
  | neg f ih => simp [Fm.eval, Fm.sem, ← ih]
  | and f g ihf ihg => simp [Fm.eval, Fm.sem, ← ihf, ← ihg]

set_option maxHeartbeats 3000000 in
theorem accFn_eq (hp : 5 ≤ p) (v : IAcc p → Bool) :
    accFn p v = fun _ => acceptBit p (fun j => v (Sum.inl (Sum.inl j)))
      (fun i => v (Sum.inl (Sum.inr (finProdFinEquiv.symm i))))
      (fun i => v (Sum.inr (finProdFinEquiv.symm i))) := by
  have h1 := lmb_onesB p hp
  have e0 : reg (initF 32 (wid p) (srcAcc p) v) 0 = fun k => v (Sum.inl (Sum.inl k)) := rfl
  have e1 : reg (initF 32 (wid p) (srcAcc p) v) 1 = fun k => v (Sum.inl (Sum.inr (0, k))) := rfl
  have e2 : reg (initF 32 (wid p) (srcAcc p) v) 2 = fun k => v (Sum.inl (Sum.inr (1, k))) := rfl
  have e3 : reg (initF 32 (wid p) (srcAcc p) v) 3 = fun k => v (Sum.inl (Sum.inr (2, k))) := rfl
  have e4 : reg (initF 32 (wid p) (srcAcc p) v) 4 = fun k => v (Sum.inl (Sum.inr (3, k))) := rfl
  have e5 : reg (initF 32 (wid p) (srcAcc p) v) 5 = fun k => v (Sum.inl (Sum.inr (4, k))) := rfl
  have e6 : reg (initF 32 (wid p) (srcAcc p) v) 6 = fun k => v (Sum.inl (Sum.inr (5, k))) := rfl
  have e10 : reg (initF 32 (wid p) (srcAcc p) v) 10 = fun k => v (Sum.inr (3, k)) := rfl
  have e11 : reg (initF 32 (wid p) (srcAcc p) v) 11 = fun k => v (Sum.inr (4, k)) := rfl
  have e12 : reg (initF 32 (wid p) (srcAcc p) v) 12 = fun k => v (Sum.inr (5, k)) := rfl
  have e13 : reg (initF 32 (wid p) (srcAcc p) v) 13 = onesB p := rfl
  have e14 : reg (initF 32 (wid p) (srcAcc p) v) 14 = zerosB p := rfl
  funext u
  unfold accFn
  set R := runF p 32 progAcc (initF 32 (wid p) (srcAcc p) v) with hR
  set rb : Fin (wid p) → Bool := fun k => v (Sum.inl (Sum.inl k)) with hrb
  set G : Fin 6 → Fin (wid p) → Bool := fun s k => v (Sum.inl (Sum.inr (s, k))) with hG
  set H : Fin 6 → Fin (wid p) → Bool := fun s k => v (Sum.inr (s, k)) with hH
  have f15 : reg R 15 = mulC p (G 0) (onesB p) := by simp [hR, progAcc, runF, stepF, e1, e13, hG]
  have f16 : reg R 16 = mulC p (G 1) (onesB p) := by simp [hR, progAcc, runF, stepF, e2, e13, hG]
  have f17 : reg R 17 = mulC p (G 2) rb := by simp [hR, progAcc, runF, stepF, e3, e0, hG, hrb]
  have f18 : reg R 18 = mulC p (G 3) (onesB p) := by simp [hR, progAcc, runF, stepF, e4, e13, hG]
  have f19 : reg R 19 = mulC p (G 4) rb := by simp [hR, progAcc, runF, stepF, e5, e0, hG, hrb]
  have f20 : reg R 20 = mulC p (G 5) rb := by simp [hR, progAcc, runF, stepF, e6, e0, hG, hrb]
  have f21 : reg R 21 = mulC p (H 3) (onesB p) := by simp [hR, progAcc, runF, stepF, e10, e13, hH]
  have f22 : reg R 22 = mulC p (H 4) (onesB p) := by simp [hR, progAcc, runF, stepF, e11, e13, hH]
  have f23 : reg R 23 = mulC p (H 5) (onesB p) := by simp [hR, progAcc, runF, stepF, e12, e13, hH]
  have f24 : reg R 24 = mulC p rb (onesB p) := by simp [hR, progAcc, runF, stepF, e0, e13, hrb]
  have f25 : reg R 25 = mulC p rb (mulC p (G 0) (onesB p)) := by
    simp [hR, progAcc, runF, stepF, e0, e1, e13, hG, hrb]
  have f26 : reg R 26 = mulC p (reg R 18) (reg R 22) := by simp [hR, progAcc, runF, stepF]
  have f27 : reg R 27 = mulC p (reg R 19) (reg R 21) := by simp [hR, progAcc, runF, stepF]
  have f28 : reg R 28 = mulC p (reg R 18) (reg R 23) := by simp [hR, progAcc, runF, stepF]
  have f29 : reg R 29 = mulC p (reg R 20) (reg R 21) := by simp [hR, progAcc, runF, stepF]
  have f30 : reg R 30 = mulC p (reg R 19) (reg R 23) := by simp [hR, progAcc, runF, stepF]
  have f31 : reg R 31 = mulC p (reg R 20) (reg R 22) := by simp [hR, progAcc, runF, stepF]
  have f14 : reg R 14 = zerosB p := by simp [hR, progAcc, runF, stepF, e14]
  refine Bool.eq_iff_iff.mpr ?_
  rw [Fm.eval_iff]
  have hz : zerosB p = toBitsZ p 0 := toBitsZ_zero.symm
  unfold acceptBit
  rw [decide_eq_true_iff, decodeU_eq_G6, decodeU_eq_G6]
  simp only [accFm, knownF, hzF, xzF, orF, Fm.sem, f14, f15, f16, f17, f18, f19, f20, f21, f22, f23, f24, f25,
    f26, f27, f28, f29, f30, f31, hz, Equiv.symm_apply_apply]
  simp only [mulC, lmb_toBitsZ, toBitsZ_eq_iff, h1, inKnown_iff_minors, inF, twist, G6, mul_one, one_mul]
  simp only [hG, hH, hrb, lmb]
  tauto



/-- Size constant of the acceptance circuit. -/
def KAC : ℕ := 46 + 2 * (77 + 2 * initK 13 32 + runK 32 1 progAcc.length) + fmK 32 accFm

theorem accFn_lc {c : ℕ} (hc : MulModCirc c) (hp : 5 ≤ p) :
    LC (c * wid p ^ 2 + c + wid p + 1) KAC (accFn p) := by
  set B := c * wid p ^ 2 + c + wid p + 1 with hB
  have hM := mulLC hc p hp
  have hℓ : wid p ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hI : LC B (initK 13 32) (initF 32 (wid p) (srcAcc p) : (IAcc p → Bool) → Ctx 32 (wid p)) :=
    LC.init 13 (by simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith) hℓ _
  have hR : LC B (runK 32 1 progAcc.length) (runF p 32 progAcc) := LC.run hM hℓ progAcc
  have hF : LC B (fmK 32 accFm) (fun (w : Ctx 32 (wid p)) (_ : Unit) => accFm.eval w) := LC.fm hB1 hℓ accFm
  have h1 := LC.comp hI hR 77 (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]; nlinarith)
  have h2 := LC.comp h1 hF 46 (by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit]; nlinarith)
  exact h2.congr rfl

end Accept

/-- Size bound of the acceptance circuit. -/
def acC (c : ℕ) : ℕ := KAC * (c + 1)

theorem accFn_cap {c : ℕ} (hc : MulModCirc c) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    Cap (ι := Fin (wid p + 6 * wid p + 6 * wid p)) (κ := Fin 1)
      (fun v _ => acceptBit p (fun j => v (Fin.castAdd _ (Fin.castAdd _ j)))
        (fun j => v (Fin.castAdd _ (Fin.natAdd _ j))) (fun j => v (Fin.natAdd _ j)))
      (acC c * wid p ^ 2 + acC c) (acC c * wid p ^ 2 + acC c) := by
  have h := accFn_lc p hc hp
  let e : IAcc p ≃ Fin (wid p + 6 * wid p + 6 * wid p) :=
    (Equiv.sumCongr ((Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv) finProdFinEquiv).trans
      finSumFinEquiv
  have h2 := Cap.reindex e (Equiv.ofUnique Unit (Fin 1)) h
  have hl := wid_le_sq p
  have hb : KAC * (c * wid p ^ 2 + c + wid p + 1) ≤ acC c * wid p ^ 2 + acC c := by
    unfold acC; nlinarith [Nat.zero_le KAC]
  refine (h2.mono hb hb).congr ?_
  funext v k
  simp only [Function.comp_apply]
  rw [accFn_eq p hp]
  show acceptBit p (fun j => v (e (Sum.inl (Sum.inl j))))
    (fun i => v (e (Sum.inl (Sum.inr (finProdFinEquiv.symm i))))) (fun i => v (e (Sum.inr (finProdFinEquiv.symm i)))) = _
  have a1 : (fun j => v (e (Sum.inl (Sum.inl j)))) = fun j => v (Fin.castAdd _ (Fin.castAdd _ j)) := by
    funext j; simp [e]
  have a2 : (fun i => v (e (Sum.inl (Sum.inr (finProdFinEquiv.symm i))))) =
      fun j => v (Fin.castAdd _ (Fin.natAdd _ j)) := by
    funext j
    simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.apply_symm_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have a3 : (fun i => v (e (Sum.inr (finProdFinEquiv.symm i)))) = fun j => v (Fin.natAdd _ j) := by
    funext j
    simp only [e, Equiv.trans_apply, Equiv.sumCongr_apply, Sum.map_inl, Sum.map_inr, Equiv.apply_symm_apply,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  rw [a1, a2, a3]

/-- The acceptance bit of the verification step, computed by a Toffoli circuit with clean ancillas, from the ratio
(`ℓ` bits), the six limbs of a generator and the six limbs of the known element. The size is `O(ℓ²)` with a constant
depending only on the constant of `MulModCirc`, which is the classical schoolbook multiplication of two `ℓ`-bit
numbers reduced modulo `p`, simulated reversibly; it is taken as a hypothesis. -/
theorem acceptCirc {c : ℕ} (hc : MulModCirc c) (p : ℕ) [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ (n : ℕ) (cs : List (CG n)) (rr : Fin (wid p) → Fin n) (gg hh : Fin (6 * wid p) → Fin n) (o : Fin 1 → Fin n),
      (∀ g ∈ cs, g.WF) ∧ Function.Injective rr ∧ Function.Injective gg ∧ Function.Injective hh ∧
      Function.Injective o ∧ (∀ i j, rr i ≠ gg j) ∧ (∀ i j, rr i ≠ hh j) ∧ (∀ i j, gg i ≠ hh j) ∧
      (∀ i j, rr i ≠ o j) ∧ (∀ i j, gg i ≠ o j) ∧ (∀ i j, hh i ≠ o j) ∧
      cs.length ≤ acC c * wid p ^ 2 + acC c ∧ n ≤ acC c * wid p ^ 2 + acC c ∧
      Computes noOracle (cs.map CG.toI) (Fin.append (Fin.append rr gg) hh) o
        (fun v _ => acceptBit p (fun j => v (Fin.castAdd _ (Fin.castAdd _ j)))
          (fun j => v (Fin.castAdd _ (Fin.natAdd _ j))) (fun j => v (Fin.natAdd _ j))) := by
  obtain ⟨m, cs, rr, gg, hh, o, h1, h2, h3, h4, h5, d1, d2, d3, d4, d5, d6, hm, hl, hc'⟩ :=
    Cap.computes_split3 (accFn_cap hc p hp)
  exact ⟨m, cs, rr, gg, hh, o, h1, h2, h3, h4, h5, d1, d2, d3, d4, d5, d6, hl, hm, hc'⟩

/-- Non-vacuity of the equality circuit: the instance for strings of length `0`, where the test is always true. -/
theorem eqCirc_zero : ∃ (n : ℕ) (cs : List (CG n)) (a b : Fin 0 → Fin n) (o : Fin 1 → Fin n),
    cs.length ≤ 2 ∧ Computes noOracle (cs.map CG.toI) (Fin.append a b) o
      (fun v _ => decide ((fun j => v (Fin.castAdd 0 j)) = (fun j => v (Fin.natAdd 0 j)))) := by
  obtain ⟨n, cs, a, b, o, -, -, -, -, -, -, -, -, hl, hc⟩ := eqCirc 0
  exact ⟨n, cs, a, b, o, by simpa using hl, hc⟩

end U03M3
