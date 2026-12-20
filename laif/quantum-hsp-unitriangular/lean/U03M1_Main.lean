import Units.T12_Post

/-!
Non-vacuity and failing cases for the substitution lemma and the post-processing lemma.
-/

namespace U03M1
open Targets

/-- The empty circuit computes the identity on zero registers. -/
theorem computes_empty (nP : ℕ) :
    Computes noOracle (([] : List (CG nP)).map CG.toI) (fun x : Fin 0 => x.elim0) (fun x : Fin 0 => x.elim0)
      (fun x => x) := by
  intro b _
  have : xorInto (fun x : Fin 0 => x.elim0) ((fun x : Bits 0 => x) (readReg (fun x : Fin 0 => x.elim0) b)) b = b := by
    funext q; simp [xorInto]
  rw [this]; simp [run]

/-- Instance of the substitution lemma: empty circuit, empty gate list, `m = 0`. -/
theorem substC_run_nonvac (ψ : Bits 0 → ℂ) :
    run noOracle (substC ([] : List (CG 0)) (fun x : Fin 0 => x.elim0) (fun x : Fin 0 => x.elim0)
        ([] : Circ 0 0 0)) (extZ 0 ψ) = extZ 0 (run noOracle ([] : Circ 0 0 0) ψ) :=
  substC_run (nS := 0) ([] : List (CG 0)) (by simp) (fun x => x.elim0) (fun x => x.elim0)
    (fun x y => x.elim0) (fun x => x) (computes_empty 0) noOracle noOracle (fun z => rfl) [] (by simp) ψ

/-- Instance of the post-processing lemma: empty circuits, `k = k' = 0`, `F = id`. -/
theorem post_process_nonvac :
    ∃ (T2 : Circ (0 + 0) 0 0) (out2 : Fin 0 → Fin (0 + 0)),
      ((∀ i ∈ ([] : Circ 0 0 0), i.WF) → ∀ i ∈ T2, i.WF) ∧ Function.Injective out2 ∧
        queries T2 = queries ([] : Circ 0 0 0) ∧ T2.length = ([] : Circ 0 0 0).length + ([] : List (CG 0)).length ∧
        ∀ (O : Bits 0 → Bits 0) (w' : Bits 0),
          outProb O T2 out2 w' = ∑ w : Bits 0, if (fun x : Bits 0 => x) w = w' then
            outProb O ([] : Circ 0 0 0) (fun x : Fin 0 => x.elim0) w else 0 :=
  post_process (N1 := 0) (nP := 0) ([] : Circ 0 0 0) (fun x : Fin 0 => x.elim0) ([] : List (CG 0)) (by simp)
    (fun x : Fin 0 => x.elim0) (fun x : Fin 0 => x.elim0) (fun x => x.elim0) (fun x => x.elim0)
    (fun x y => x.elim0) (fun x => x.elim0) (fun x => x) (computes_empty 0)

/-- Failing case for the post-processing formula: the output law of the empty circuit with a
single output bit equals the point mass at the constant `true` map, and a different map `F'`
makes the claimed formula false. -/
theorem post_process_wrong_F (T2 : Circ (0 + 0) 0 0) (out2 : Fin 1 → Fin (0 + 0)) (O : Bits 0 → Bits 0)
    (F F' : Bits 0 → Bits 1) (hF : ∀ w, F w = fun _ => true) (hF' : ∀ w, F' w = fun _ => false)
    (h : ∀ w' : Bits 1, outProb O T2 out2 w' = ∑ w : Bits 0, if F w = w' then
        outProb O ([] : Circ 0 0 0) (fun x : Fin 0 => x.elim0) w else 0) :
    ¬ ∀ w' : Bits 1, outProb O T2 out2 w' = ∑ w : Bits 0, if F' w = w' then
        outProb O ([] : Circ 0 0 0) (fun x : Fin 0 => x.elim0) w else 0 := by
  intro h'
  have h1 := h (fun _ => true)
  have h2 := h' (fun _ => true)
  have hs : ∀ a b : Bits 0, a = b := fun a b => Subsingleton.elim a b
  have e : ∀ w : Bits 0, outProb O ([] : Circ 0 0 0) (fun x : Fin 0 => x.elim0) w = 1 := by
    intro w
    simp [outProb, run, basis, hs _ w]
  have hfun : (fun _ : Fin 1 => false) ≠ (fun _ : Fin 1 => true) := by
    intro hh; have := congrFun hh 0; simp at this
  simp [hF, hF', e, hfun] at h1 h2
  rw [h1] at h2; norm_num at h2

/-- Failing case for the substitution lemma: for the oracle pair with `Or (FΦ z) ≠ G z`, the
conclusion fails on a one-query circuit. -/
theorem substC_run_needs_hFG :
    ¬ ∀ ψ : Bits 1 → ℂ,
      run (fun _ : Bits 0 => fun _ : Fin 1 => true)
          (substC ([] : List (CG 0)) (fun x : Fin 0 => x.elim0) (fun x : Fin 0 => x.elim0)
            ([Instr.query (fun x : Fin 0 => x.elim0) (fun j : Fin 1 => j)] : Circ 1 0 1)) (extZ 0 ψ) =
        extZ 0 (run (fun _ : Bits 0 => fun _ : Fin 1 => false)
          ([Instr.query (fun x : Fin 0 => x.elim0) (fun j : Fin 1 => j)] : Circ 1 0 1) ψ) := by
  intro h
  have := congrFun (h (basis (fun _ => true))) (fun _ => false)
  simp [substC, subI, gadget, run, Instr.apply, extZ, Blank, restr, xorInto, basis] at this
  have a : restr 0 (xorInto (fun j : Fin 1 => j) (fun _ : Fin 1 => true) fun _ : Fin 1 => false)
      = fun _ => true := by
    funext q; simp [restr, xorInto]
  have b : xorInto (fun j : Fin 1 => j) (fun _ : Fin 1 => false) (restr 0 fun _ : Fin 1 => false)
      ≠ fun _ => true := by
    intro hh; have := congrFun hh 0; simp [restr, xorInto] at this
  rw [if_pos a, if_neg b] at this
  norm_num at this

end U03M1
