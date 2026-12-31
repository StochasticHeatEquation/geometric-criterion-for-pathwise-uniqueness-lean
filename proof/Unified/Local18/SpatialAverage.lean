import Unified.Local18.SpatialPoint

/-! The raw splitting inequalities are proved before passing from
nonnegative extended integrals to finite real costs. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

variable {a b R d j C α : ℝ} {g : HeatGrid} {n : ℕ}

theorem field_section (hu : Paths.PredictableField F.predictable u)
    (t : ℝ≥0) (ω : Ω) : Measurable (u t ω) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  exact hm.comp ((measurable_const (a := (t,ω))).prodMk measurable_id)

theorem far_average (q : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    (a b R d j C : ℝ) (g : HeatGrid) (n k : ℕ) :
    (∫⁻ z, ENNReal.ofReal (heatCost a b R k z) ∂farLaw P X u a b R d j C g n) ≤
      ENNReal.ofReal (∫ s in Ioc 0 (stepTime n/2),
        cutMean P X a b R d j C g n (heatWindow a b R k) s) := by
  rw [far_expand P h.adapted h.predictable,cut_average q h.adapted h.cadlag h.initial h.fixed
    a b R d j C g n (A := heatWindow a b R k) measurableSet_Ioo]
  apply lintegral_mono_ae
  filter_upwards [ae_restrict_of_ae (physical_density h n)] with ω hw
  apply lintegral_mono_ae
  filter_upwards [hw,ae_restrict_mem measurableSet_Ioc] with s he hs
  exact far_at_cut a b R d j C g n k hs (field_section h.predictable _ _) he

theorem far_partial_meas (ad : Adapted F X) (hu : Paths.PredictableField F.predictable u)
    (a b R d j C : ℝ) (g : HeatGrid) (n k : ℕ) :
    Measurable (fun z : Ω × ℝ => ∫⁻ y, farTerm X u a b R d j C g n k (z.1,z.2,y)) := by
  have m : Measurable (heatCost a b R k) := kernel_window_meas a b R k
  have f : Measurable (farTerm X u a b R d j C g n k) :=
    (far_charge_meas ad hu a b R d j C g n).mul (m.ennreal_ofReal.comp (far_point_meas n))
  have hm : Measurable (fun z : (Ω × ℝ) × ℝ => (z.1.1,z.1.2,z.2)) := by fun_prop
  exact (f.comp hm).lintegral_prod_right'

theorem iterated_le {Q : Measure Ω} {ν : Measure ℝ} [SFinite ν] {f g k : Ω → ℝ → ℝ≥0∞}
    (mk : Measurable (Function.uncurry k))
    (h : ∀ᵐ ω ∂Q, ∀ᵐ s ∂ν, f ω s ≤ g ω s + k ω s) :
    (∫⁻ ω, ∫⁻ s, f ω s ∂ν ∂Q) ≤
      (∫⁻ ω, ∫⁻ s, g ω s ∂ν ∂Q) + ∫⁻ ω, ∫⁻ s, k ω s ∂ν ∂Q := by
  rw [← lintegral_add_right _ (mk.lintegral_prod_right (ν := ν))]
  apply lintegral_mono_ae
  filter_upwards [h] with ω hw
  rw [← lintegral_add_right _ (show Measurable (k ω) from mk.comp measurable_prodMk_left)]
  exact lintegral_mono_ae hw

set_option maxHeartbeats 600000 in
theorem split_average (q : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    (a b d j C : ℝ) (hr : 4 ≤ R) (n : ℕ) :
    ENNReal.ofReal (∫ s in Ioc 0 (stepTime n/2),
        cutMean P X a b R d j C denseHeatGrid n (heatWindow a b R (n+1)) s) ≤
      (∫⁻ z, ENNReal.ofReal (nearField X u a b R n z)
        ∂nearLaw P X a b R d j C denseHeatGrid n) +
      ∫⁻ z, ENNReal.ofReal (heatCost a b R (n+1) z)
        ∂farLaw P X u a b R d j C denseHeatGrid n := by
  have m := far_partial_meas h.adapted h.predictable a b R d j C denseHeatGrid n (n+1)
  rw [cut_average q h.adapted h.cadlag h.initial h.fixed a b R d j C denseHeatGrid n
    (A := heatWindow a b R (n+1)) measurableSet_Ioo,near_expand h.adapted h.cadlag h.predictable,
    far_expand P h.adapted h.predictable]
  refine iterated_le ?_ ?_
  · exact m
  filter_upwards [ae_restrict_of_ae (physical_density h n),ae_restrict_of_ae h.cadlag] with ω hw hc
  filter_upwards [hw,ae_restrict_mem measurableSet_Ioc,cut_bound_ae hc a b R d j C n]
    with s he hs hb
  exact split_at_cut hr hs (field_section h.predictable _ _) he hb

end Unified.Local18
