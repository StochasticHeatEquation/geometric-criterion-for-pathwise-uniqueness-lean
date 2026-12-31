import Unified.Local18.SpatialAverage
import Unified.Local18.WindowSplit

/-! The explicit far measure and the dense cut give the full
decomposition. Only the already derived near first moment is used. -/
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

theorem heat_cost_nn (a b R : ℝ) (k : ℕ) (z : ℝ × ℝ) : 0 ≤ heatCost a b R k z :=
  integral_nonneg fun _ => heatKernel_nonneg _ _

theorem far_integrable (q : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    (a b R d j C : ℝ) (g : HeatGrid) (n k : ℕ) :
    Integrable (heatCost a b R k) (farLaw P X u a b R d j C g n) :=
  ⟨(kernel_window_meas a b R k).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ (heat_cost_nn a b R k))).mpr
      ((far_average q h a b R d j C g n k).trans_lt ENNReal.ofReal_lt_top)⟩

theorem far_budget (q : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    (∫ z, heatCost a b R n z ∂farLaw P X u a b R d j C g n) ≤
      ∫ s in Ioc 0 (stepTime n/2), fullSlice P X a b R d j C g n s := by
  have e : fullSlice P X a b R d j C g n =
      cutMean P X a b R d j C g n (heatWindow a b R n) := by
    funext s
    rw [fullSlice,backward_read]
    rfl
  have hn (s) : 0 ≤ fullSlice P X a b R d j C g n s :=
    integral_nonneg fun _ => backward_nonneg ..
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp
  rw [e,ofReal_integral_eq_lintegral_ofReal (far_integrable q h a b R d j C g n n)
    (ae_of_all _ (heat_cost_nn a b R n))]
  exact far_average q h a b R d j C g n n

theorem split_budget (q : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    (hr : 4 ≤ R) (hi : Integrable (nearField X u a b R n)
      (nearLaw P X a b R d j C denseHeatGrid n)) :
    (∫ s in Ioc 0 (stepTime n/2), slice P X a b R d j C denseHeatGrid n s) ≤
      (∫ z, nearField X u a b R n z ∂nearLaw P X a b R d j C denseHeatGrid n) +
        farMean a b R n (farLaw P X u a b R d j C denseHeatGrid n) := by
  have e : EqOn (slice P X a b R d j C denseHeatGrid n)
      (cutMean P X a b R d j C denseHeatGrid n (heatWindow a b R (n+1)))
      (Ioc 0 (stepTime n/2)) := by
    intro s hs
    simp only [cutMean,slice,reading_step X a b R (n+1) hs]
  have nn := near_field_nonneg (near_weight_meas h.adapted h.cadlag a b R d j C denseHeatGrid n) hr u
  have nf := ae_of_all (farLaw P X u a b R d j C denseHeatGrid n) (heat_cost_nn a b R (n+1))
  change _ ≤ _ + ∫ z, heatCost a b R (n+1) z ∂farLaw P X u a b R d j C denseHeatGrid n
  have hn := integral_nonneg_of_ae nn
  have hf := integral_nonneg_of_ae nf
  apply (ENNReal.ofReal_le_ofReal_iff (add_nonneg hn hf)).mp
  rw [setIntegral_congr_fun measurableSet_Ioc e,ENNReal.ofReal_add hn hf,
    ofReal_integral_eq_lintegral_ofReal hi nn,
    ofReal_integral_eq_lintegral_ofReal (far_integrable q h a b R d j C denseHeatGrid n (n+1)) nf]
  exact split_average q h a b d j C hr n

theorem dense_split (q : PoleMeans P F X) (h : Paths.PathData P F α μ X u)
    (hr : 4 ≤ R) (hab : b-a = 1) (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (tests : ∀ n i,
      let l := probe (barrier d j C n) i
      LaplaceTest (P.restrict (lives X a b R d j C denseHeatGrid n))
        (backwardWindow X a b R n) (windowDrift X u a b R (d+j) j n l)
        (stepTime n / 2).toNNReal l (d+j)) :
    WindowSplit P X u a b R d j C denseHeatGrid := by
  intro n
  have iz := (slices_integrable q h.adapted h.cadlag h.initial h.fixed
    a b R d j C denseHeatGrid n).2
  have hi := (near_integral q h hr hab hd hj hc iz (tests n)).1
  exact ⟨farLaw P X u a b R d j C denseHeatGrid n,
    far_law_support h.adapted h.predictable a b R d j C denseHeatGrid n,
    far_integrable q h a b R d j C denseHeatGrid n n,
    far_budget q h a b R d j C denseHeatGrid n,split_budget q h hr hi⟩

end Unified.Local18
