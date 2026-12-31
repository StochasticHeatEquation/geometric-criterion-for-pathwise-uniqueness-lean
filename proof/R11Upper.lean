import R6White
import R11WhiteUpper
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (WhiteData whiteRecord white_meas WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
open DotCM.Order43
open Unified.Couple.Lip (slice)
open SHEUnified.Group22.PathReader (fromPath_measurable)
set_option maxHeartbeats 3200000

open DotCM.Order43
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge Unified.Theory10 Unified.Couple.Lip
open scoped Unified.Conv
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData} {s h : ℝ≥0} {x : ℝ} {w : WhiteData → ℝ}

theorem upper_white43 (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (n : ℕ) :
    UpperWhite W (whole hξ) γ μ (physical s h x)
      (leftDensity (Strong.track (fun ω => r (μ,edit (physical s h x) (whiteRecord W ω))))) n := by
  let Q := physical s h x
  let Z := whiteRecord W
  let D := edit Q ∘ Z
  let z := fun e => r (μ,e)
  let v := leftDensity (Strong.track (z ∘ D))
  have sol := Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr
  have mZ : MeasurePreserving Z P (P.map Z) := ⟨white_meas W,rfl⟩
  have mD := (edit_qmp W (physical s h x) (physical_bounds s hh x).1).comp
    mZ.quasiMeasurePreserving
  have hd : Adapted F (Strong.track (z ∘ D)) := by
    intro t
    exact ((state_known W hξ hγ hr μ t).comp (edit_past W t (physical s h x))).comp (array_known W t)
  have mz : Measurable z := hr.measurable.comp measurable_prodMk_left
  have sq := transfer_square43 mZ.measurable mD mz n (ordinary_square (b:=whole hξ) sol n)
  have pv : Paths.PredictableField F.predictable v := SHEUnified.Group22.PathReader.predictable hd
  have src : ScalarData P F n none (shifted Q (whole hξ) γ v) :=
    box_scalar Q _ (cast_pred (amplitude_pred (whole hξ).scheme γ pv))
      (sq.mono fun _ hw => amplitude_square (whole hξ) (by linarith [hγ.1]) hγ.2.le pv hw)
  obtain ⟨p,f,M,j,e⟩ := upper_white W hξ hγ hr μ Q (n:ℝ≥0)
  refine ⟨p,f,M,j,?_⟩
  filter_upwards [e,asSource_eq src (DS5.L08Gate.zeroAtoms F)] with ω he hs
  have eq : Group16Stop.source (stableHeat none) (n:ℝ≥0) (spatialDomain none)
      (asSource n (shifted Q (whole hξ) γ v) (DS5.L08Gate.zeroAtoms F) ω) =
      heatInput n (cellDensity Q (amplitude (whole hξ).scheme γ v) ω) := by
    rw [Group16Stop.source,hs,OrderChain.StabilityB.Bridge.combined,Fin.sum_univ_zero,add_zero,
      show spatialDomain none = univ by rfl,univ_prod_univ,setIntegral_univ]
    rfl
  change ∀ᵐ p ∂Clock.spaceTime (n:ℝ≥0), (v p.1.toNNReal ω p.2 : ℝ) =
    HeatStart.evolve μ p.1 p.2 + Group16Stop.source (stableHeat none) (n:ℝ≥0)
      (spatialDomain none) (asSource n (shifted Q (whole hξ) γ v)
        (DS5.L08Gate.zeroAtoms F) ω) p + M n ω p
  rw [eq]
  exact he

end DotCM.Fields
#check @DotCM.Fields.upper_white43
#print axioms DotCM.Fields.upper_white43
