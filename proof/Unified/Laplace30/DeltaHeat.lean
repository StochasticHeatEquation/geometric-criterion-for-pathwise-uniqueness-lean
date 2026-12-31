import Unified.Laplace30.PairFiber
import Unified.Laplace30.B106Family

/-! Direct additive comparison and monotonicity for every regularized
solution. No lattice passage and no convergence assumption enter. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local18 Unified.Local18.Focus Real
open Unified.Local17.Physical (powerIndex)
open G23.JointLaw (whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
local instance : BorelSpace State := Theory15.stateBorel
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {α γ : ℝ} {Ω : Type u} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {r : Regularization α} {X Y : Paths.Process Ω} {s h : ℝ≥0}
    {D : ClockRoot.Driver P F α} {μ ν : State} {a b : Paths.Field Ω}

theorem order_B106 (ok : RootAux.Admissible α γ)
    (hx : SchemePath D r.scheme γ (μ+ν) X a) (hy : SchemePath D r.scheme γ μ Y b) :
    ∀ᵐ ω ∂P, ∀ t, (Y t ω).toMeasure ≤ (X t ω).toMeasure := by
  have ho : μ.toMeasure ≤ (μ+ν).toMeasure := by
    rw [FiniteMeasure.toMeasure_add]
    exact Measure.le_add_right le_rfl
  cases D with
  | white W =>
    obtain ⟨_,_,_,_,_,_,_,H⟩ := Strong.white_regular_input.{u} r.regular ok
    have k := (H W).2
    filter_upwards [((k (μ+ν)).2.2.2.1 hx).1,((k μ).2.2.2.1 hy).1,(k μ).2.2.2.2 _ ho]
      with ω hz hw hu
    intro t
    rw [←hz t,←hw t]
    exact hu t
  | @marked δ N =>
    obtain ⟨_,_,_,_,_,_,_,H⟩ := Strong.marked_regular_input.{u} δ r.regular ok
    have k := (H N).2
    filter_upwards [((k (μ+ν)).2.2.2.1 hx).1,((k μ).2.2.2.1 hy).1,(k μ).2.2.2.2 _ ho]
      with ω hz hw hu
    intro t
    rw [←hz t,←hw t]
    exact hu t

theorem observation_gap {f : ℝ → ℝ} {L : ℝ} (hf : Test f L)
    {η ζ : State} (ord : η.toMeasure ≤ ζ.toMeasure) :
    payoff f η - payoff f ζ ≤ obs f (variationState ζ η) * payoff f η := by
  have e : obs f ζ = obs f (variationState ζ η) + obs f η := by
    rw [obs,ordered_sum ord,integral_add_measure (hf.int _) (hf.int _)]
    rfl
  have h := mul_le_mul_of_nonneg_right
    (Real.add_one_le_exp (-obs f (variationState ζ η))) (exp_pos (-obs f η)).le
  unfold payoff
  rw [e,neg_add,exp_add]
  linarith

theorem delta_heat_B106 (ok : RootAux.Admissible α γ)
    (hx : SchemePath D r.scheme γ (μ+ν) X a) (hy : SchemePath D r.scheme γ μ Y b)
    (hh : 0 < h) {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    let A := ∫ ω, payoff f (Y h ω) ∂P
    let B := ∫ ω, payoff f (X h ω) ∂P
    0 ≤ A-B ∧ A-B ≤ ∫ x, smooth h f x ∂ν.toMeasure := by
  have ord := order_B106 ok hx hy
  have hz := gap_law hx hy ord
  have mx := ((scheme_data hx).adapted h).mono (F.le h) le_rfl
  have my := ((scheme_data hy).adapted h).mono (F.le h) le_rfl
  have ix : Integrable (fun ω => payoff f (X h ω)) P := (hf.payoff_int (P.map (X h))).comp_aemeasurable mx.aemeasurable
  have iy : Integrable (fun ω => payoff f (Y h ω)) P := (hf.payoff_int (P.map (Y h))).comp_aemeasurable my.aemeasurable
  obtain ⟨hi,he⟩ := borel_mean hz hh hf.measurable hf.nonneg hf.bound
  constructor
  · exact sub_nonneg.mpr (integral_mono_ae ix iy (ord.mono fun ω ho =>
      hf.payoff_decreasing (ho h)))
  · simp_rw [smooth_original]
    rw [←integral_sub iy ix,←he]
    apply integral_mono_ae (iy.sub ix) hi
    filter_upwards [ord] with ω ho
    exact (observation_gap hf (ho h)).trans (mul_le_of_le_one_right
      (hf.obs_nn _) (hf.payoff_le _))

end Unified.Laplace30
