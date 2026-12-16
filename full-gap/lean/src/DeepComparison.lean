import Shifted
import Bridge

noncomputable section
namespace Compare729
open Twin Filter Topology

theorem deep_bulk_limit :
    Tendsto (fun n => deepTotal n - Edge.bulk n) atTop (𝓝 0) := by
  have h := bridge_limit.sub deep_difference
  rw [sub_zero] at h
  refine h.congr' (Eventually.of_forall fun n => ?_)
  dsimp only
  ring

end Compare729
