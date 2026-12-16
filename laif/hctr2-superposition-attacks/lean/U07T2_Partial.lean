import Mathlib
import SimonHCTR.Recovery

/-!
# Universal forgery for HCTR2 with a partial last block

The rest of a message is a group `R` in which every element is its own negative. For `l` full
blocks and a last block of `r` bits (`r` below the block size), `R = (Fin l → K) × (Fin r → ZMod 2)`.
The hash of the rest is `c + lam N`, where `c` collects the tweak, the length and the padding bit
of the last block (all independent of the content) and `lam` is additive: the content of the
partial block enters through its zero padding, so the padding bit cancels in every difference.
The keystream is a function of the middle value with values in `R`, which covers the truncation
of the last keystream block.
-/
namespace U07T2

open SimonHCTR

/-- The data of one HCTR2 instance with rests in the group `R`. -/
structure PKey (K R : Type*) [CommRing K] [AddCommGroup R] where
  E : K → K
  Einv : K → K
  L : K
  X : K → R
  c : K
  lam : R →+ K

namespace PKey

variable {K R : Type*} [CommRing K] [CharP K 2] [AddCommGroup R] (k : PKey K R)

/-- The hash of a rest. -/
def H (N : R) : K := k.c + k.lam N

/-- HCTR2 encryption of `(M, N)`. -/
def enc (M : K) (N : R) : K × R :=
  let MM := M + k.H N
  let UU := k.E MM
  let S := MM + UU + k.L
  let V := N + k.X S
  (UU + k.H V, V)

/-- HCTR2 decryption of `(U, V)`. -/
def dec (U : K) (V : R) : K × R :=
  let UU := U + k.H V
  let MM := k.Einv UU
  let S := MM + UU + k.L
  let N := V + k.X S
  (MM + k.H N, N)

theorem H_add (N δ : R) : k.H (N + δ) = k.H N + k.lam δ := by
  simp [H, map_add, add_assoc]

/-- Shift identity for encryption. -/
theorem enc_shift (M : K) (N δ : R) :
    k.enc (M + k.lam δ) (N + δ) = k.enc M N + (k.lam δ, δ) := by
  have hMM : M + k.lam δ + k.H (N + δ) = M + k.H N := by
    rw [H_add]
    calc M + k.lam δ + (k.H N + k.lam δ) = M + k.H N + k.lam δ + k.lam δ := by abel
      _ = M + k.H N := add_add_cancel_right _ _
  simp only [enc, hMM]
  ext
  · simp only [Prod.fst_add]
    rw [add_right_comm N δ, H_add]; abel
  · simp only [Prod.snd_add]
    exact add_right_comm _ _ _

/-- Shift identity for decryption. -/
theorem dec_shift (U : K) (V δ : R) :
    k.dec (U + k.lam δ) (V + δ) = k.dec U V + (k.lam δ, δ) := by
  have hUU : U + k.lam δ + k.H (V + δ) = U + k.H V := by
    rw [H_add]
    calc U + k.lam δ + (k.H V + k.lam δ) = U + k.H V + k.lam δ + k.lam δ := by abel
      _ = U + k.H V := add_add_cancel_right _ _
  simp only [dec, hUU]
  ext
  · simp only [Prod.fst_add]
    rw [add_right_comm V δ, H_add]; abel
  · simp only [Prod.snd_add]
    exact add_right_comm _ _ _

/-- The hidden subgroup `{(lam δ, δ)}`. -/
def S : AddSubgroup (K × R) := (k.lam.prod (AddMonoidHom.id R)).range

theorem mem_S {x : K × R} : x ∈ k.S ↔ ∃ δ, (k.lam δ, δ) = x := by
  simp [S]

variable (h2R : ∀ x : R, x + x = 0)
include h2R

theorem forge {s : K × R} (hs : s ∈ k.S) (P : K × R) :
    k.enc P.1 P.2 = k.enc (P + s).1 (P + s).2 + s ∧
      k.dec P.1 P.2 = k.dec (P + s).1 (P + s).2 + s := by
  obtain ⟨δ, rfl⟩ := (k.mem_S).1 hs
  obtain ⟨M, N⟩ := P
  have hKR : ∀ y : K × R, y + (k.lam δ, δ) + (k.lam δ, δ) = y := by
    intro y
    ext
    · simp only [Prod.fst_add]
      have : k.lam δ + k.lam δ = 0 := CharTwo.add_self_eq_zero (R := K) (k.lam δ)
      rw [add_assoc, this, add_zero]
    · simp only [Prod.snd_add]; rw [add_assoc, h2R, add_zero]
  constructor
  · have := k.enc_shift M N δ
    simp only [Prod.mk_add_mk]
    rw [this, hKR]
  · have := k.dec_shift M N δ
    simp only [Prod.mk_add_mk]
    rw [this, hKR]

end PKey

/-! ## A partial last block -/

section Partial

variable {K : Type*} [Field K] [CharP K 2]

/-- A last block of `r` bits. -/
abbrev Part (r : ℕ) := Fin r → ZMod 2

/-- Rest of `l` full blocks followed by a partial block of `r` bits. -/
abbrev Rest (K : Type*) (l r : ℕ) := (Fin l → K) × Part r

theorem rest_add_self {l r : ℕ} (x : Rest K l r) : x + x = 0 := by
  ext i
  · simp only [Prod.fst_add, Pi.add_apply, Prod.fst_zero, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _
  · simp only [Prod.snd_add, Pi.add_apply, Prod.snd_zero, Pi.zero_apply]
    exact CharTwo.add_self_eq_zero _

/-- The additive part of the polynomial hash on `l` full blocks and a zero-padded last block:
the last block has the lowest power of the key. -/
def lamPart (l r : ℕ) (w : K) (pad : Part r →+ K) : Rest K l r →+ K where
  toFun x := lamPoly l w x.1 * w + pad x.2 * w
  map_zero' := by simp
  map_add' x y := by simp [map_add, add_mul]; ring

/-- `lamPart` is the polynomial hash on `l + 1` blocks of the rest with the padded last block. -/
theorem lamPart_eq (l r : ℕ) (w : K) (pad : Part r →+ K) (x : Rest K l r) :
    lamPart l r w pad x = lamPoly (l + 1) w (Fin.snoc x.1 (pad x.2)) := by
  simp only [lamPart, AddMonoidHom.coe_mk, ZeroHom.coe_mk, lamPoly_apply, Fin.sum_univ_castSucc,
    Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, Finset.sum_mul]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    have : l + 1 - (i : ℕ) = (l - (i : ℕ)) + 1 := by have := i.2; omega
    rw [this, pow_succ]; ring
  · simp

/-- Theorem 2 for HCTR2 with a partial last block: for every nonempty rest (a full block or at
least one bit), `S` has a nonzero element, and for every nonzero `s` in `S` and every target
`P` of the same length, `P + s ≠ P`, `Enc P = Enc (P + s) + s`, `Dec P = Dec (P + s) + s`. -/
theorem thm2_partial {l r : ℕ} (hne : 1 ≤ l ∨ 1 ≤ r) (k : PKey K (Rest K l r)) :
    (∃ s ∈ k.S, s ≠ 0) ∧ ∀ s ∈ k.S, s ≠ 0 → ∀ P : K × Rest K l r,
      P + s ≠ P ∧ k.enc P.1 P.2 = k.enc (P + s).1 (P + s).2 + s ∧
        k.dec P.1 P.2 = k.dec (P + s).1 (P + s).2 + s := by
  refine ⟨?_, fun s hs hs0 P => ⟨fun h => hs0 (by simpa using h),
    (k.forge rest_add_self hs P).1, (k.forge rest_add_self hs P).2⟩⟩
  have : ∃ δ : Rest K l r, δ ≠ 0 := by
    rcases hne with hl | hr
    · refine ⟨(Pi.single ⟨0, hl⟩ 1, 0), fun h => ?_⟩
      have := congrFun (congrArg Prod.fst h) ⟨0, hl⟩
      simp at this
    · refine ⟨(0, Pi.single ⟨0, hr⟩ 1), fun h => ?_⟩
      have := congrFun (congrArg Prod.snd h) ⟨0, hr⟩
      simp at this
  obtain ⟨δ, hδ⟩ := this
  refine ⟨(k.lam δ, δ), (k.mem_S).2 ⟨δ, rfl⟩, fun h => hδ ?_⟩
  exact congrArg Prod.snd h

end Partial

end U07T2
