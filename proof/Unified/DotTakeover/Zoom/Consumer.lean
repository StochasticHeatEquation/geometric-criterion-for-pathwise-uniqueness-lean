import Unified.DotTakeover.Zoom.ScaleOriginal
import Unified.DotTakeover.Zoom.Screen

noncomputable section
open MeasureTheory Unified Unified.Local16
open Unified.Local17.Physical (powerIndex actualLaw Law)
namespace Unified.DotTakeover.Zoom
universe v w

theorem rectangle_scale {Q : Law} {α γ q r : ℝ} (law : actualLaw.{w} Q α γ)
    (ha : RootAux.Admissible α γ) (hj : α*γ < q) (hq : q < α) (hr : 0 < r) :
    RectangleScreen.GoodScale.{v} (power Q (powerIndex α γ)) α γ (α*γ) q (powerIndex α γ) r ∧
    RectangleScreen.Scale.{v} (power Q (powerIndex α γ)) α γ (α*γ) q (powerIndex α γ) r := by
  obtain ⟨M,hm,s⟩ := short_actual.{v} ha hj hq
  have t := good_scale_transition ha hj hq hr hm s
    (box_at_of_limit law ha hr (terminal_limits ha))
  exact ⟨t,screen_scale t⟩

end Unified.DotTakeover.Zoom
