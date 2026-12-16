import Mathlib
import TupA
import TupC2
/-!
# Rows 8 to 10 of the table at memory exactly the listed value

For the memories `0.18`, `0.1825`, `0.1846` of the table, admissible configurations with `k = 4`
whose memory exponent is at most the listed memory and whose cost-formula value is at most the listed
time plus `1e-6`. Logarithms are enclosed by rational intervals decided by the kernel.
-/
namespace U09T1
open Real TupC2

/-- Tolerance of the six-decimal table for times. -/
noncomputable def eps1 : ℝ := 1 / 10 ^ 6

/-- A table row at the listed memory: an admissible configuration with `k` tuples, memory exponent
at most `M` and cost-formula value at most `T + eps1`. -/
def RowArith1 (k : ℕ) (M T : ℝ) : Prop :=
  ∃ (L : List (ℝ × ℝ)) (m : ℝ), L.length + 1 = k ∧ Admissible m L ∧ m ≤ M ∧
    sieveTime m L ≤ T + eps1

/-- Configuration of table row 8 at memory at most `0.18`: chain cosines and bucket cosines. -/
noncomputable def L_n08 : List (ℝ × ℝ) := [((0.391491:ℝ), (0.308036:ℝ)), ((0.413146:ℝ), (0.356507:ℝ)), ((0.571285:ℝ), (0.356507:ℝ))]

lemma row08_exact : RowArith1 4 0.18 0.288084 := by
  have pt1 := p_enc (0.391491:ℝ) ((391491:ℚ)/1000000) (by push_cast; norm_num) 0 17 (-240017916543/2000000000000) (-240017916369/2000000000000) (by decide +kernel)
  have pa1 := p_enc (0.308036:ℝ) ((77009:ℚ)/250000) (by push_cast; norm_num) 0 13 (-143828865039/2000000000000) (-71914432467/1000000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.308036:ℝ) (0.308036:ℝ) (0.391491:ℝ) ((77009:ℚ)/250000) ((77009:ℚ)/250000) ((391491:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-211532415649/2000000000000) (-42306483099/400000000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.391491:ℝ) (0.308036:ℝ) (0.308036:ℝ) ((391491:ℚ)/1000000) ((77009:ℚ)/250000) ((77009:ℚ)/250000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 19 (-307721467153/2000000000000) (-30772146693/200000000000) (by decide +kernel)
  have pt2 := p_enc (0.413146:ℝ) ((206573:ℚ)/500000) (by push_cast; norm_num) 0 18 (-27001594049/200000000000) (-54003188059/400000000000) (by decide +kernel)
  have pa2 := p_enc (0.356507:ℝ) ((356507:ℚ)/1000000) (by push_cast; norm_num) 0 15 (-196107147857/2000000000000) (-98053573857/1000000000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.356507:ℝ) (0.356507:ℝ) (0.413146:ℝ) ((356507:ℚ)/1000000) ((356507:ℚ)/1000000) ((206573:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-71522577653/500000000000) (-71522577601/500000000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.413146:ℝ) (0.356507:ℝ) (0.356507:ℝ) ((206573:ℚ)/500000) ((356507:ℚ)/1000000) ((356507:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 21 (-71999820649/400000000000) (-71999820597/400000000000) (by decide +kernel)
  have pt3 := p_enc (0.571285:ℝ) ((114257:ℚ)/200000) (by push_cast; norm_num) 1 30 (-569964319301/2000000000000) (-569964318167/2000000000000) (by decide +kernel)
  have pa3 := p_enc (0.356507:ℝ) ((356507:ℚ)/1000000) (by push_cast; norm_num) 0 15 (-196107147857/2000000000000) (-98053573857/1000000000000) (by decide +kernel)
  have Wa3 := Wf_enc (0.356507:ℝ) (0.356507:ℝ) (0.571285:ℝ) ((356507:ℚ)/1000000) ((356507:ℚ)/1000000) ((114257:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-254590381633/2000000000000) (-31823797681/250000000000) (by decide +kernel)
  have Wt3 := Wf_enc (0.571285:ℝ) (0.356507:ℝ) (0.356507:ℝ) ((114257:ℚ)/200000) ((356507:ℚ)/1000000) ((356507:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 26 (-157111888269/500000000000) (-628447551901/2000000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.391491:ℝ), (0.413146:ℝ), (0.571285:ℝ)] := by
    apply chain4_ok _ _ _ (1.103185386:ℝ) (1.103185389:ℝ) (1.142569357:ℝ) (1.142569361:ℝ) <;> norm_num
  refine ⟨L_n08, memOf L_n08, by simp [L_n08], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_n08], rfl, ?_, by simpa [L_n08] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_n08, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_n08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.391491:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.308036:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.308036:ℝ) (0.308036:ℝ) (0.391491:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.391491:ℝ) (0.308036:ℝ) (0.308036:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.413146:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356507:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.413146:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.413146:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.571285:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356507:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.571285:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.571285:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps1, max_def] at *
      linarith
    · intro x hx
      simp only [L_n08, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_n08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
        generalize p (0.391491:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.308036:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.308036:ℝ) (0.308036:ℝ) (0.391491:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.391491:ℝ) (0.308036:ℝ) (0.308036:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.413146:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.356507:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.413146:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.413146:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.571285:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.356507:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.571285:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.571285:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        norm_num [eps1, max_def] at *
        linarith
    · dsimp only [L_n08]
      simp only [Admissible, memOf, ell, noExcess, L_n08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.391491:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.308036:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.308036:ℝ) (0.308036:ℝ) (0.391491:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.391491:ℝ) (0.308036:ℝ) (0.308036:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.413146:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356507:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.413146:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.413146:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.571285:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.356507:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.571285:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.571285:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps1, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_n08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.391491:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.308036:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.308036:ℝ) (0.308036:ℝ) (0.391491:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.391491:ℝ) (0.308036:ℝ) (0.308036:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.413146:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356507:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.413146:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.413146:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.571285:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356507:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.571285:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.571285:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps1, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_n08, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.391491:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.308036:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.308036:ℝ) (0.308036:ℝ) (0.391491:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.391491:ℝ) (0.308036:ℝ) (0.308036:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.413146:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356507:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.413146:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.413146:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.571285:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.356507:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.356507:ℝ) (0.356507:ℝ) (0.571285:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.571285:ℝ) (0.356507:ℝ) (0.356507:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps1, max_def] at *
    split_ifs <;> linarith


/-- Configuration of table row 9 at memory at most `0.1825`: chain cosines and bucket cosines. -/
noncomputable def L_n09 : List (ℝ × ℝ) := [((0.409019:ℝ), (0.319268:ℝ)), ((0.421383:ℝ), (0.347448:ℝ)), ((0.562522:ℝ), (0.347448:ℝ))]

lemma row09_exact : RowArith1 4 0.1825 0.287445 := by
  have pt1 := p_enc (0.409019:ℝ) ((409019:ℚ)/1000000) (by push_cast; norm_num) 0 18 (-264125280503/2000000000000) (-33015660039/250000000000) (by decide +kernel)
  have pa1 := p_enc (0.319268:ℝ) ((79817:ℚ)/250000) (by push_cast; norm_num) 0 14 (-155103497399/2000000000000) (-77551748643/1000000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.319268:ℝ) (0.319268:ℝ) (0.409019:ℝ) ((79817:ℚ)/250000) ((79817:ℚ)/250000) ((409019:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 16 (-225472490223/2000000000000) (-225472490059/2000000000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.409019:ℝ) (0.319268:ℝ) (0.319268:ℝ) ((409019:ℚ)/1000000) ((79817:ℚ)/250000) ((79817:ℚ)/250000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 20 (-334494273327/2000000000000) (-66898854617/400000000000) (by decide +kernel)
  have pt2 := p_enc (0.421383:ℝ) ((421383:ℚ)/1000000) (by push_cast; norm_num) 0 18 (-70506008631/500000000000) (-3525300429/25000000000) (by decide +kernel)
  have pa2 := p_enc (0.347448:ℝ) ((43431:ℚ)/125000) (by push_cast; norm_num) 0 15 (-185605626129/2000000000000) (-37121125199/400000000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.347448:ℝ) (0.347448:ℝ) (0.421383:ℝ) ((43431:ℚ)/125000) ((43431:ℚ)/125000) ((421383:ℚ)/1000000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 18 (-10743138277/80000000000) (-26857845673/200000000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.421383:ℝ) (0.347448:ℝ) (0.347448:ℝ) ((421383:ℚ)/1000000) ((43431:ℚ)/125000) ((43431:ℚ)/125000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 21 (-9124921633/50000000000) (-72999373011/400000000000) (by decide +kernel)
  have pt3 := p_enc (0.562522:ℝ) ((281261:ℚ)/500000) (by push_cast; norm_num) 1 32 (-137210281123/500000000000) (-274420561687/1000000000000) (by decide +kernel)
  have pa3 := p_enc (0.347448:ℝ) ((43431:ℚ)/125000) (by push_cast; norm_num) 0 15 (-185605626129/2000000000000) (-37121125199/400000000000) (by decide +kernel)
  have Wa3 := Wf_enc (0.347448:ℝ) (0.347448:ℝ) (0.562522:ℝ) ((43431:ℚ)/125000) ((43431:ℚ)/125000) ((281261:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-242156731101/2000000000000) (-121078365463/1000000000000) (by decide +kernel)
  have Wt3 := Wf_enc (0.562522:ℝ) (0.347448:ℝ) (0.347448:ℝ) ((281261:ℚ)/500000) ((43431:ℚ)/125000) ((43431:ℚ)/125000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 28 (-75674028683/250000000000) (-121078445661/400000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.409019:ℝ), (0.421383:ℝ), (0.562522:ℝ)] := by
    apply chain4_ok _ _ _ (1.087180756:ℝ) (1.087180759:ℝ) (1.125043562:ℝ) (1.125043566:ℝ) <;> norm_num
  refine ⟨L_n09, memOf L_n09, by simp [L_n09], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_n09], rfl, ?_, by simpa [L_n09] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_n09, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_n09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.409019:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.319268:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.319268:ℝ) (0.319268:ℝ) (0.409019:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.409019:ℝ) (0.319268:ℝ) (0.319268:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.421383:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347448:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.421383:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421383:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.562522:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347448:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.562522:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.562522:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps1, max_def] at *
      linarith
    · intro x hx
      simp only [L_n09, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_n09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
        generalize p (0.409019:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.319268:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.319268:ℝ) (0.319268:ℝ) (0.409019:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.409019:ℝ) (0.319268:ℝ) (0.319268:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.421383:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.347448:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.421383:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.421383:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.562522:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.347448:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.562522:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.562522:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        norm_num [eps1, max_def] at *
        linarith
    · dsimp only [L_n09]
      simp only [Admissible, memOf, ell, noExcess, L_n09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.409019:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.319268:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.319268:ℝ) (0.319268:ℝ) (0.409019:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.409019:ℝ) (0.319268:ℝ) (0.319268:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.421383:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347448:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.421383:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421383:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.562522:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.347448:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.562522:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.562522:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps1, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_n09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.409019:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.319268:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.319268:ℝ) (0.319268:ℝ) (0.409019:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.409019:ℝ) (0.319268:ℝ) (0.319268:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.421383:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347448:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.421383:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421383:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.562522:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347448:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.562522:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.562522:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps1, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_n09, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.409019:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.319268:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.319268:ℝ) (0.319268:ℝ) (0.409019:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.409019:ℝ) (0.319268:ℝ) (0.319268:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.421383:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347448:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.421383:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421383:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.562522:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.347448:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.347448:ℝ) (0.347448:ℝ) (0.562522:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.562522:ℝ) (0.347448:ℝ) (0.347448:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps1, max_def] at *
    split_ifs <;> linarith


/-- Configuration of table row 10 at memory at most `0.1846`: chain cosines and bucket cosines. -/
noncomputable def L_n10 : List (ℝ × ℝ) := [((0.421838:ℝ), (0.327592:ℝ)), ((0.427498:ℝ), (0.340665:ℝ)), ((0.556086:ℝ), (0.340665:ℝ))]

lemma row10_exact : RowArith1 4 0.1846 0.287305 := by
  have pt1 := p_enc (0.421838:ℝ) ((210919:ℚ)/500000) (by push_cast; norm_num) 0 18 (-141348603509/1000000000000) (-282697206813/2000000000000) (by decide +kernel)
  have pa1 := p_enc (0.327592:ℝ) ((40949:ℚ)/125000) (by push_cast; norm_num) 0 14 (-163779364803/2000000000000) (-40944841171/500000000000) (by decide +kernel)
  have Wa1 := Wf_enc (0.327592:ℝ) (0.327592:ℝ) (0.421838:ℝ) ((40949:ℚ)/125000) ((40949:ℚ)/125000) ((210919:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-23608645581/200000000000) (-236086455639/2000000000000) (by decide +kernel)
  have Wt1 := Wf_enc (0.421838:ℝ) (0.327592:ℝ) (0.327592:ℝ) ((210919:ℚ)/500000) ((40949:ℚ)/125000) ((40949:ℚ)/125000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 21 (-14200171921/80000000000) (-44375537221/250000000000) (by decide +kernel)
  have pt2 := p_enc (0.427498:ℝ) ((213749:ℚ)/500000) (by push_cast; norm_num) 0 19 (-72789659379/500000000000) (-58231727461/400000000000) (by decide +kernel)
  have pa2 := p_enc (0.340665:ℝ) ((68133:ℚ)/200000) (by push_cast; norm_num) 0 15 (-177967640427/2000000000000) (-177967640297/2000000000000) (by decide +kernel)
  have Wa2 := Wf_enc (0.340665:ℝ) (0.340665:ℝ) (0.427498:ℝ) ((68133:ℚ)/200000) ((68133:ℚ)/200000) ((213749:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-51200813589/400000000000) (-256004067759/2000000000000) (by decide +kernel)
  have Wt2 := Wf_enc (0.427498:ℝ) (0.340665:ℝ) (0.340665:ℝ) ((213749:ℚ)/500000) ((68133:ℚ)/200000) ((68133:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 21 (-184597532517/1000000000000) (-369195064767/2000000000000) (by decide +kernel)
  have pt3 := p_enc (0.556086:ℝ) ((278043:ℚ)/500000) (by push_cast; norm_num) 1 33 (-533726091093/2000000000000) (-106745217997/400000000000) (by decide +kernel)
  have pa3 := p_enc (0.340665:ℝ) ((68133:ℚ)/200000) (by push_cast; norm_num) 0 15 (-177967640427/2000000000000) (-177967640297/2000000000000) (by decide +kernel)
  have Wa3 := Wf_enc (0.340665:ℝ) (0.340665:ℝ) (0.556086:ℝ) ((68133:ℚ)/200000) ((68133:ℚ)/200000) ((278043:ℚ)/500000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 0 17 (-116519843569/1000000000000) (-233039686969/2000000000000) (by decide +kernel)
  have Wt3 := Wf_enc (0.556086:ℝ) (0.340665:ℝ) (0.340665:ℝ) ((278043:ℚ)/500000) ((68133:ℚ)/200000) ((68133:ℚ)/200000) (by push_cast; norm_num) (by push_cast; norm_num) (by push_cast; norm_num) 1 29 (-147199534451/500000000000) (-588798136657/2000000000000) (by decide +kernel)
  have hchain : chainOK 1 [(0.421838:ℝ), (0.427498:ℝ), (0.556086:ℝ)] := by
    apply chain4_ok _ _ _ (1.075325066:ℝ) (1.075325069:ℝ) (1.112171463:ℝ) (1.112171468:ℝ) <;> norm_num
  refine ⟨L_n10, memOf L_n10, by simp [L_n10], ?_, ?_, ?_⟩
  · refine ⟨by simp [L_n10], rfl, ?_, by simpa [L_n10] using hchain, ?_, ?_, ?_⟩
    · intro x hx
      simp only [L_n10, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> norm_num [LevelOK, wq]
    · simp only [Admissible, memOf, ell, noExcess, L_n10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.421838:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421838:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421838:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.427498:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427498:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.427498:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.556086:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556086:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.556086:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps1, max_def] at *
      linarith
    · intro x hx
      simp only [L_n10, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      all_goals
        dsimp only
        simp only [Admissible, memOf, ell, noExcess, L_n10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
        push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
        generalize p (0.421838:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421838:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.421838:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.427498:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427498:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.427498:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.556086:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556086:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        generalize Wf (0.556086:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
        norm_num [eps1, max_def] at *
        linarith
    · dsimp only [L_n10]
      simp only [Admissible, memOf, ell, noExcess, L_n10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
      push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
      generalize p (0.421838:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421838:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.421838:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.427498:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427498:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.427498:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.556086:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556086:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      generalize Wf (0.556086:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
      norm_num [eps1, max_def] at *
      repeat' apply And.intro
      all_goals linarith
  · simp only [Admissible, memOf, ell, noExcess, L_n10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.421838:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421838:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421838:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.427498:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427498:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.427498:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.556086:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556086:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.556086:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps1, max_def] at *
    linarith
  · simp only [Admissible, memOf, ell, noExcess, L_n10, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, cc, sieveTime]
    push_cast at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3
    generalize p (0.421838:ℝ) = x_pt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.327592:ℝ) = x_pa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.327592:ℝ) (0.327592:ℝ) (0.421838:ℝ) = x_Wa1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.421838:ℝ) (0.327592:ℝ) (0.327592:ℝ) = x_Wt1 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.427498:ℝ) = x_pt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.427498:ℝ) = x_Wa2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.427498:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt2 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.556086:ℝ) = x_pt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize p (0.340665:ℝ) = x_pa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.340665:ℝ) (0.340665:ℝ) (0.556086:ℝ) = x_Wa3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    generalize Wf (0.556086:ℝ) (0.340665:ℝ) (0.340665:ℝ) = x_Wt3 at pt1 pa1 Wa1 Wt1 pt2 pa2 Wa2 Wt2 pt3 pa3 Wa3 Wt3 ⊢
    norm_num [eps1, max_def] at *
    split_ifs <;> linarith


end U09T1
