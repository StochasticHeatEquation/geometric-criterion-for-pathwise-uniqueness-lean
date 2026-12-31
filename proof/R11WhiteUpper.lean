import L43L08.SpatialProjection
import R11UpperWhite
import R4WhiteBox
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

theorem transfer_square43 {E : Type*} [MeasurableSpace E] {Z D : Ω → E} {z : E → Strong.Cad}
    (mZ : Measurable Z) (mD : QuasiMeasurePreserving D P (P.map Z)) (mz : Measurable z)
    (T : ℝ≥0)
    (h : ∀ᵐ ω ∂P, MemLp (slice (castField (leftDensity (Strong.track (z ∘ Z)))) ω) 2
      (Clock.spaceTime T)) :
    ∀ᵐ ω ∂P, MemLp (slice (castField (leftDensity (Strong.track (z ∘ D)))) ω) 2
      (Clock.spaceTime T) := by
  have : SFinite (Clock.spaceTime T) := by rw [Clock.spaceTime]; infer_instance
  have hm : MeasurableSet {e : E | MemLp (slice (castField (leftDensity (Strong.track z))) e)
      2 (Clock.spaceTime T)} := by
    apply square_meas
    have mf : Measurable (fun p : E × ℝ × ℝ => ((p.2.1.toNNReal,(z p.1).val),p.2.2)) :=
      (measurable_snd.fst.real_toNNReal.prodMk
        (measurable_subtypeVal.comp (mz.comp measurable_fst))).prodMk measurable_snd.snd
    exact (fromPath_measurable.comp mf).coe_nnreal_real
  have hh : ∀ᵐ e ∂P.map Z, MemLp (slice (castField (leftDensity (Strong.track z))) e)
      2 (Clock.spaceTime T) := (ae_map_iff mZ.aemeasurable hm).mpr h
  exact mD.ae hh

variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData} {s h : ℝ≥0} {x : ℝ} {w : WhiteData → ℝ}

theorem white_order43 (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (w : WhiteData → ℝ) :
    let Z := whiteRecord W
    let D := edit (physical s h x) ∘ Z
    let z := fun e => r (μ,e)
    let A := {ω | 0 < w (Z ω)}
    (∀ n : ℕ, UpperWhite W (whole hξ) γ μ (physical s h x)
      (leftDensity (Strong.track (z ∘ D))) n) →
      ∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω := by
  intro Z D z A up
  have sol := Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr
  have mZ : MeasurePreserving Z P (P.map Z) := ⟨white_meas W,rfl⟩
  have mD := (edit_qmp W (physical s h x) (physical_bounds s hh x).1).comp
    mZ.quasiMeasurePreserving
  have hd : Adapted F (Strong.track (z ∘ D)) := by
    intro t
    exact ((state_known W hξ hγ hr μ t).comp (edit_past W t (physical s h x))).comp (array_known W t)
  have mz : Measurable z := hr.measurable.comp measurable_prodMk_left
  apply order_of_strips43 s mZ.measurable mD mz sol.data.leftDensity
  intro n
  have sq := transfer_square43 mZ.measurable mD mz n (ordinary_square (b:=whole hξ) sol n)
  exact (physical_white (b:=whole hξ) (physical s h x) sol (by linarith [hγ.1]) hγ.2.le
    (SHEUnified.Group22.PathReader.predictable hd) sq (up n)).mono fun _ hw _ => hw

end DotCM.Fields
