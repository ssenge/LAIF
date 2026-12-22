import Mathlib
import CdsBcastCore

/-!
# Tables as lists of entries

A table entry is sent as a slot: the state, the target vertex and state, the number of crossing
edges (below `L`), the rank of the target (at most `R`) and a code of the value, which is `none`
for `⊥` and otherwise a cost, two centres and the two ends of a crossing edge with that key.

* `decT_encT`: decoding the list of the finite entries of a table with fewer than `L` crossing
  edges gives back the table there, and `⊤` elsewhere, when the list fits into `K` slots.
* `rkT_encT`: the rank attached to a target in the list is the rank the sender holds for it, and
  every target of a finite entry gets one.
-/

namespace CdsBcastMsg

open SimpleGraph Finset CdsConnect CdsLocal CdsCongest CdsTables CdsTabRec CdsBcastCore
open Classical

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
variable (id : V → ℕ) (L R K : ℕ)

/-- Codes of values. -/
abbrev Code (V : Type) := Option (Fin 3 × V × V × V × V)

/-- Table entries. -/
abbrev Ent (V : Type) (L R : ℕ) := S3 × V × S3 × Fin L × Fin (R + 1) × Code V

/-- The value of a code. -/
def valOf : Code V → Val
  | none => ((⊥ : WithBot Key) : Val)
  | some (c, a, b, u, w) => ((keyD id c.1 a b u w : WithBot Key) : Val)

/-- A code of a value, if there is one. -/
noncomputable def codeOf (x : Val) : Code V :=
  if h : ∃ c : Code V, valOf id c = x then Classical.choose h else none

theorem valOf_codeOf {x : Val} (h : ∃ c : Code V, valOf id c = x) :
    valOf id (codeOf id x) = x := by
  unfold codeOf; rw [dif_pos h]; exact Classical.choose_spec h

theorem code_exists {T : Finset V} {ctr : V → V} {x : Val}
    (hx : IsKeyVal (T := T) (ctr := ctr) id x) (hfin : x < ⊤) : ∃ c : Code V, valOf id c = x := by
  rcases hx with rfl | rfl | ⟨e, rfl⟩
  · exact absurd hfin (lt_irrefl _)
  · exact ⟨none, rfl⟩
  · exact ⟨some (⟨cost T e, by have := cost_le (T := T) e; omega⟩, ctr e.1, ctr e.2, e.1, e.2), rfl⟩

/-- The keys of the finite entries with fewer than `L` crossing edges. -/
noncomputable def keys (tb : S3 → V × S3 → ℕ → Val) : Finset (S3 × V × S3 × Fin L) :=
  Finset.univ.filter (fun e => tb e.1 (e.2.1, e.2.2.1) e.2.2.2.1 < ⊤)

/-- The entry of a key. -/
noncomputable def mkEnt (tb : S3 → V × S3 → ℕ → Val) (rk : V → ℕ) (e : S3 × V × S3 × Fin L) :
    Ent V L R :=
  (e.1, e.2.1, e.2.2.1, e.2.2.2, ⟨rk e.2.1 % (R + 1), Nat.mod_lt _ (Nat.succ_pos R)⟩,
    codeOf id (tb e.1 (e.2.1, e.2.2.1) e.2.2.2.1))

/-- A table as a list of at most `K` entries. -/
noncomputable def encT (tb : S3 → V × S3 → ℕ → Val) (rk : V → ℕ) : Fin K → Option (Ent V L R) :=
  fun j => if hj : j.1 < (keys L tb).toList.length then
    some (mkEnt id L R tb rk ((keys L tb).toList.get ⟨j.1, hj⟩)) else none

/-- The table read from a list of entries. -/
noncomputable def decT (m : Fin K → Option (Ent V L R)) (s : S3) (q : V × S3) (h : ℕ) : Val :=
  if hh : h < L then
    (if hx : ∃ rc : Fin (R + 1) × Code V, ∃ j, m j = some (s, q.1, q.2, ⟨h, hh⟩, rc.1, rc.2) then
      valOf id (Classical.choose hx).2 else ⊤)
  else ⊤

/-- The rank attached to a target in a list of entries. -/
noncomputable def rkT (m : Fin K → Option (Ent V L R)) (x : V) : Option ℕ :=
  if hx : ∃ e : Ent V L R, (∃ j, m j = some e) ∧ e.2.1 = x then
    some (Classical.choose hx).2.2.2.2.1.1 else none

variable {id L R K}

theorem mem_encT {tb : S3 → V × S3 → ℕ → Val} {rk : V → ℕ} {j : Fin K} {e : Ent V L R}
    (h : encT id L R K tb rk j = some e) :
    ∃ e₀ ∈ keys L tb, e = mkEnt id L R tb rk e₀ := by
  unfold encT at h
  split_ifs at h with hj
  · cases h
    exact ⟨_, (Finset.mem_toList).mp (List.get_mem _ _), rfl⟩

theorem exists_encT {tb : S3 → V × S3 → ℕ → Val} {rk : V → ℕ} (hK : (keys L tb).card ≤ K)
    {e₀ : S3 × V × S3 × Fin L} (he : e₀ ∈ keys L tb) :
    ∃ j, encT id L R K tb rk j = some (mkEnt id L R tb rk e₀) := by
  obtain ⟨n, hn⟩ := List.mem_iff_get.mp ((Finset.mem_toList).mpr he)
  have hlen : (keys L tb).toList.length = (keys L tb).card := Finset.length_toList _
  refine ⟨⟨n.1, by have := n.2; omega⟩, ?_⟩
  unfold encT
  rw [dif_pos n.2]
  simp only [Fin.eta, hn]

theorem decT_encT {tb : S3 → V × S3 → ℕ → Val} {rk : V → ℕ} (hK : (keys L tb).card ≤ K)
    (hcode : ∀ s q h, tb s q h < ⊤ → ∃ c : Code V, valOf id c = tb s q h) (s : S3) (q : V × S3)
    (h : ℕ) : decT id L R K (encT id L R K tb rk) s q h = if h < L then tb s q h else ⊤ := by
  unfold decT
  by_cases hh : h < L
  · rw [dif_pos hh, if_pos hh]
    by_cases hfin : tb s q h < ⊤
    · have he : (s, q.1, q.2, (⟨h, hh⟩ : Fin L)) ∈ keys L tb := by
        simp [keys, hfin]
      have hx : ∃ rc : Fin (R + 1) × Code V, ∃ j, encT id L R K tb rk j =
          some (s, q.1, q.2, ⟨h, hh⟩, rc.1, rc.2) := by
        obtain ⟨j, hj⟩ := exists_encT (id := id) (R := R) (rk := rk) hK he
        exact ⟨(_, _), j, hj⟩
      rw [dif_pos hx]
      obtain ⟨j, hj⟩ := Classical.choose_spec hx
      obtain ⟨e₀, -, he₀⟩ := mem_encT hj
      simp only [mkEnt, Prod.mk.injEq] at he₀
      obtain ⟨h1, h2, h3, h4, -, h6⟩ := he₀
      rw [h6, ← h1, ← h2, ← h3, ← h4]
      exact valOf_codeOf id (hcode s q h hfin)
    · rw [dif_neg]
      · exact (not_lt.mp hfin).antisymm le_top
      · rintro ⟨rc, j, hj⟩
        obtain ⟨e₀, he₀m, he₀⟩ := mem_encT hj
        simp only [mkEnt, Prod.mk.injEq] at he₀
        obtain ⟨h1, h2, h3, h4, -, -⟩ := he₀
        apply hfin
        have := (Finset.mem_filter.mp he₀m).2
        rw [← h1, ← h2, ← h3, ← h4] at this
        exact this
  · rw [dif_neg hh, if_neg hh]

theorem rkT_encT {tb : S3 → V × S3 → ℕ → Val} {rk : V → ℕ} (hK : (keys L tb).card ≤ K)
    (x : V) :
    (∀ y, rkT L R K (encT id L R K tb rk) x = some y →
      (∃ e₀ ∈ keys L tb, e₀.2.1 = x) ∧ y = rk x % (R + 1)) ∧
    ((∃ s t h, h < L ∧ tb s (x, t) h < ⊤) → (rkT L R K (encT id L R K tb rk) x).isSome) := by
  constructor
  · intro y hy
    unfold rkT at hy
    split_ifs at hy with hx
    · cases hy
      obtain ⟨⟨j, hj⟩, hx2⟩ := Classical.choose_spec hx
      obtain ⟨e₀, he₀m, he₀⟩ := mem_encT hj
      rw [he₀] at hx2 ⊢
      simp only [mkEnt] at hx2 ⊢
      exact ⟨⟨e₀, he₀m, hx2⟩, by rw [hx2]⟩
  · rintro ⟨s, t, h, hh, hfin⟩
    have he : (s, x, t, (⟨h, hh⟩ : Fin L)) ∈ keys L tb := by simp [keys, hfin]
    obtain ⟨j, hj⟩ := exists_encT (id := id) (R := R) (rk := rk) hK he
    unfold rkT
    rw [dif_pos ⟨_, ⟨j, hj⟩, rfl⟩]
    rfl

end CdsBcastMsg
