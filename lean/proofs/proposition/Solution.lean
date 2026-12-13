import Target
import Dyadic354.Main

theorem wishpool_solution : wishpool_target_prop := by
  intro α β hα hβ hirr
  exact Filter.eventually_atTop.mp (Dyadic354.erdos354_part_i α β hα hβ hirr)
