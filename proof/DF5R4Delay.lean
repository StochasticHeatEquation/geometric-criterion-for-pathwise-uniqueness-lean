import DF5R4Rational
import Unified.DotTakeover.B31.HistoryMarked

/-! Obtain a single full-measure event for all real delays from countably
many separate rational pair marginals. The input family need not be
measurable as a function of the initial sample. -/
open MeasureTheory ProbabilityTheory Filter Set TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open Unified.Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1600000
local instance : Nonempty Cad := ⟨⟨fun _ => 0,IsCadlag.const⟩⟩
local instance : PolishSpace (FiniteMeasure ℝ) := Stamp.state_polish

def pairPaths {Ω : Type*} (μ ν : FiniteMeasure ℝ)
    (X Y : Paths.Process Ω) (ω : Ω) : TrackPair := (path μ X ω,path ν Y ω)

def stateAt {Ω : Type*} (X Y : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) : StatePair := (X t ω,Y t ω)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : FiniteMeasure ℝ} {α : ℝ} {u v : Paths.Field Ω} {X Y : Paths.Process Ω}
    {s : ℝ≥0}

theorem pairs_meas (px : Paths.WeakData P F α μ X u) (py : Paths.WeakData P F α ν Y v) :
    Measurable (pairPaths μ ν X Y) :=
  (path_meas px).prodMk (path_meas py)

theorem at_ae (px : Paths.WeakData P F α μ X u) (py : Paths.WeakData P F α ν Y v) :
    ∀ᵐ ω ∂P, ∀ t, evalPair t (pairPaths μ ν X Y ω) = stateAt X Y t ω := by
  filter_upwards [path_agrees px,path_agrees py] with ω a b t
  exact Prod.ext (a t) (b t)

theorem laws_ae (px : Paths.WeakData P F α μ X u) (py : Paths.WeakData P F α ν Y v)
    (t : ℝ≥0) :
    (P.map (pairPaths μ ν X Y)).map (evalPair t) = P.map (stateAt X Y t) := by
  rw [Measure.map_map (evalPair_meas _) (pairs_meas px py)]
  exact Measure.map_congr ((at_ae px py).mono fun _ e => e t)

def lawAfter (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (s : ℝ≥0)
    (X Y : Paths.Process Ω) (t : ℝ≥0) (ω : Ω) :=
  condDistrib (stateAt X Y (s+t)) (Mark.see (F s)) P (Mark.see (F s) ω)

def pathGiven (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (s : ℝ≥0)
    (μ ν : FiniteMeasure ℝ) (X Y : Paths.Process Ω) (ω : Ω) :=
  condDistrib (pairPaths μ ν X Y) (Mark.see (F s)) P (Mark.see (F s) ω)

theorem project_real (px : Paths.WeakData P F α μ X u) (py : Paths.WeakData P F α ν Y v)
    (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, lawAfter P F s X Y t ω =
      (pathGiven P F s μ ν X Y ω).map (evalPair (s+t)) := by
  have hm := (Mark.see_meas (F.le s)).aemeasurable (μ:=P)
  have eq : evalPair (s+t) ∘ pairPaths μ ν X Y =ᵐ[P] stateAt X Y (s+t) :=
    (at_ae px py).mono fun _ e => e _
  have h := condDistrib_comp hm (pairs_meas px py).aemeasurable (evalPair_meas (s+t))
  rw [condDistrib_congr_left eq] at h
  filter_upwards [ae_of_ae_map hm h] with ω hω
  rw [Kernel.map_apply _ (evalPair_meas _)] at hω
  exact hω

theorem positive_rational_to_real (px : Paths.WeakData P F α μ X u)
    (py : Paths.WeakData P F α ν Y v) (s : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ Q : Measure TrackPair, IsFiniteMeasure Q →
      (∀ q : ℚ, 0 < q → Q.map (evalPair (qtime q)) = lawAfter P F s X Y (qtime q) ω) →
      ∀ t : ℝ≥0, Q.map (evalPair t) =
        (pathGiven P F s μ ν X Y ω).map (evalPair (s+t)) := by
  filter_upwards [ae_all_iff.mpr (fun q : ℚ => project_real px py s (qtime q))] with ω hω
  intro Q hQ rational t
  haveI : IsProbabilityMeasure (pathGiven P F s μ ν X Y ω) := by unfold pathGiven; infer_instance
  exact (rational_extension (s:=s) (fun q hq => ((rational q hq).trans (hω q)).symm) t).symm

theorem recover_real (px : Paths.WeakData P F α μ X u) (py : Paths.WeakData P F α ν Y v)
    (s t : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ Q : Measure TrackPair, IsFiniteMeasure Q →
      (∀ q : ℚ, 0 < q → Q.map (evalPair (qtime q)) = lawAfter P F s X Y (qtime q) ω) →
      Q.map (evalPair t) = lawAfter P F s X Y t ω := by
  filter_upwards [positive_rational_to_real px py s,project_real px py s t] with ω a b
  exact fun Q hQ h => (a Q hQ h t).trans b.symm

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.pairs_meas
#print axioms SHEUnified.Group11.Fibre.DF5.pairs_meas
#check @SHEUnified.Group11.Fibre.DF5.at_ae
#print axioms SHEUnified.Group11.Fibre.DF5.at_ae
#check @SHEUnified.Group11.Fibre.DF5.laws_ae
#print axioms SHEUnified.Group11.Fibre.DF5.laws_ae
#check @SHEUnified.Group11.Fibre.DF5.project_real
#print axioms SHEUnified.Group11.Fibre.DF5.project_real
#check @SHEUnified.Group11.Fibre.DF5.positive_rational_to_real
#print axioms SHEUnified.Group11.Fibre.DF5.positive_rational_to_real
#check @SHEUnified.Group11.Fibre.DF5.recover_real
#print axioms SHEUnified.Group11.Fibre.DF5.recover_real
