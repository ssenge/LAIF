import U13W1_Core
import U13W1_Vec

namespace U13W1

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- An element of the real subfield of conductor 32 of norm `-31`. -/
def a32 : List ℤ := [-1,-1,-1,-1,-1,0,1,0]

theorem cert32_0 : step 16 (3 ^ 2 ^ 2 % (2 * 16)) (alphaList 16 a32) = [3,0,(-1),0,(-2),0,1,0,0,0,(-1),0,2,0,1,0] := by decide +kernel

theorem cert32_1 : step 16 (3 ^ 2 ^ 1 % (2 * 16)) [3,0,(-1),0,(-2),0,1,0,0,0,(-1),0,2,0,1,0] = [13,0,0,0,(-10),0,0,0,0,0,0,0,10,0,0,0] := by decide +kernel

theorem cert32_2 : step 16 (3 ^ 2 ^ 0 % (2 * 16)) [13,0,0,0,(-10),0,0,0,0,0,0,0,10,0,0,0] = (-31 :: List.replicate 15 0) := by decide +kernel

theorem cert32 : liter 16 3 3 (alphaList 16 a32) = (-31 :: List.replicate 15 0) := by
  simp only [liter, cert32_0, cert32_1, cert32_2]

end U13W1
