import TraceData

open Gaps.Deterministic
namespace Exact
set_option maxRecDepth 65536
set_option maxHeartbeats 10000000

theorem first_square : block 0 allVec = bits sq1 := by decide +kernel
theorem second_square : block 0 sq1 = bits sq2 := by decide +kernel
theorem third_square : block 0 sq2 = bits xs00 := by decide +kernel

theorem s00 : state 0 = xs00.toFinset := by
  have e1 := image_cert first_square
  have e2 := image_cert second_square
  have e3 := image_cert third_square
  rw [all_vec] at e1
  rw [← e3,← e2,← e1,Finset.image_image,Finset.image_image]
  rfl

end Exact
