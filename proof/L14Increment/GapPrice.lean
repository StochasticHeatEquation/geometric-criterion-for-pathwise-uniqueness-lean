import L14Increment.HeatField
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild
open scoped BoundedContinuousFunction
variable {N : ℕ} {t : ℝ≥0} {r : ℝ} {g : Test} {x u : Paths.Field Ω} {p : Control F}

open Tight Local17.Physical PathSpace
variable {i : Option Stable.Index} {δ : FiniteMeasure ℝ}
    {hg : 1/orderedAlpha i ≤ γ ∧ γ < 1}

set_option synthInstance.maxSize 900
set_option maxHeartbeats 160000

namespace Passage

open SHEClosed.Weighted L14Amplitude Group12.Increment


omit m in
theorem price_section (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (x u : Paths.Field Ω) (ω : Ω) (d : ℝ)
    (hd : u d.toNNReal ω ≤ᵐ[volume] x d.toNNReal ω) (f : Resolve.Probe) (r : ℝ) :
    (∫ y, (price_field i γ x f r ω - price_field i γ u f r ω) (d,y)) =
    Resolve.price (excessField (orderedAlpha i*γ) u (Group12.Increment.gap x u))
      (orderedAlpha i) (orderedAlpha i*γ) f r d.toNNReal ω := by
  have hp := zero_lt_one.trans (alpha_range i).1
  have hj := mul_pos hp ((one_div_pos.mpr hp).trans_le hg.1)
  unfold Resolve.price
  apply integral_congr_ae
  filter_upwards [hd] with y hy
  simp only [Pi.sub_apply,price_field,SHEClosed.Weighted.field,gap_power hj x u ω d.toNNReal y hy,mul_sub]

theorem gap_price (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (hx : Paths.PredictableField F.predictable x) (hu : Paths.PredictableField F.predictable u)
    (lx : LocalField P x) (lu : LocalField P u)
    (le : ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), u t.toNNReal ω ≤ᵐ[volume] x t.toNNReal ω)
    (f : Resolve.Probe) (r : ℝ) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, IntegrableOn
      (fun t : ℝ => Resolve.price
        (excessField (orderedAlpha i*γ) u (Group12.Increment.gap x u))
        (orderedAlpha i) (orderedAlpha i*γ) f r t.toNNReal ω)
      (Ioc (0:ℝ) (T:ℝ)) := by
  filter_upwards [heat_field i hg hx lx f r,heat_field i hg hu lu f r,le] with ω hw hv hle T
  have hi := (hw T).sub (hv T)
  unfold Clock.spaceTime at hi
  apply IntegrableOn.congr_fun_ae hi.integral_prod_left
  have he := (ae_restrict_iff' measurableSet_Ioi).mp hle
  filter_upwards [ae_restrict_mem measurableSet_Ioc,ae_restrict_of_ae he] with d hd h
  exact price_section i hg x u ω d (h hd.1) f r

end Passage

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Passage.price_section
#print axioms SHEUnified.L14Increment.Passage.gap_price
