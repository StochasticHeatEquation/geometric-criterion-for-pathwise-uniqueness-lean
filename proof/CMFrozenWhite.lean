import CMCutPair
import CMOrdinaryBox
import CMZoomWhite

/-! Frozen Gaussian field from a physical deterministic initial state. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z Prefix)
open scoped Unified.Conv

open Classical DS5.Physical
open DS5.Freeze (Averaged)
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
    [F.IsComplete P] [F.IsRightContinuous] {ξ γ q l L H : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}
    {h : ℝ≥0}

def boxPower (a γ q L : ℝ) := 8 * (DS5.Physical.upper a γ q L).toReal

theorem boxPower_nonneg (a γ q L : ℝ) : 0 ≤ boxPower a γ q L :=
  mul_nonneg (by norm_num) ENNReal.toReal_nonneg

theorem white_box_fixed (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (heat : HeatBox L l H) (hq : 1 ≤ q) (hq' : q < 2) (hh : 0 < h)
    (x : ℝ) (a : Data0) (ha : 0 < a.2)
    (hbox : Physical.focus h (Physical.powerIndex 2 γ) x a.1 ∈ Local18.box L) :
    let k := Physical.powerIndex 2 γ
    let v := frozenField (ordinaryCode r h k x) (totalWhite W) a
    Averaged P v l H ∧ Averaged P (fun p => v p ^ q) 0 (boxPower 2 γ q L) := by
  intro k v
  have y := Strong.realize_white W a.1 (b:=whole hξ) (admissible hγ) hr
  have z := zoom_white_path (b:=whole hξ) hh x y
  let X := fun t ω => solution r a.1 (Couple.whiteCode W ω) t
  have e : v = DS5.Box.fld (Zoom.field h k x (leftDensity X)) := by
    funext p
    unfold v frozenField ordinaryCode DS5.Box.fld
    rw [if_pos ha,Zoom.field_coe hh]
    rfl
  rw [e]
  exact ⟨first_mean (d:=.white (Zoom.noise W hh x)) (c:=(zoomFixed (whole hξ) hh k x).scheme)
      z hbox heat,
    power_mean (d:=.white (Zoom.noise W hh x)) (c:=(zoomFixed (whole hξ) hh k x).scheme)
      z hbox hq hq'⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem independent_full : Indep (F 0) (MeasurableSpace.comap (totalWhite W) inferInstance) P := by
  have hi := @initial_indep Ω m P _ F W Ω (F 0) id measurable_id
  change Indep (MeasurableSpace.comap (totalWhite W) inferInstance)
    (MeasurableSpace.comap id (F 0)) P at hi
  rw [MeasurableSpace.comap_id] at hi
  exact hi.symm

end DotCM.Mix
#check @DotCM.Mix.boxPower_nonneg
#print axioms DotCM.Mix.boxPower_nonneg
#check @DotCM.Mix.white_box_fixed
#print axioms DotCM.Mix.white_box_fixed
#check @DotCM.Mix.independent_full
#print axioms DotCM.Mix.independent_full
