import R10Picked
import DS5Replace
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open Zoom.Jump (markUnit mark_unit_pos)


open DS5.First (Good selector present site)
open SHEClosed.Actual.Tight.Series (MarkedPath)

theorem selected_first {ν : Measure Point} {W : Window α}
    (g : Good ν W.carrier) (present : ν W.carrier ≠ 0) :
    Gate.first W (selector ν W.carrier) ν := by
  let p := selector ν W.carrier
  have hp := DS5.First.selected g present
  have a := DS5.First.atom g hp.1.2
  obtain ⟨n,hn⟩ := g.finite
  refine ⟨by rw [hn]; finiteness,hp.1.1,le_antisymm ?_ ?_,a.1⟩
  · apply le_trans _ a.2
    apply measure_mono_ae
    filter_upwards [DS5.First.supported g] with q hq h
    exact le_antisymm h.2 (hp.2 q ⟨h.1,hq⟩)
  exact a.1.symm.trans_le (measure_mono (singleton_subset_iff.mpr
    (show p ∈ Gate.through W p from ⟨hp.1.1,le_rfl⟩)))

theorem open_low_iff {ν : Measure Point} (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (g : Good ν (Gate.actualBand α s hh x hc).carrier) :
    let W := Gate.actualBand α s hh x hc
    ν ∈ Gate.beforeLow α s hh x hc ↔ ν W.carrier ≠ 0 ∧
      Gate.rank α c ((selector ν W.carrier).2.2 / markUnit α h) < 1/2 := by
  intro W
  constructor
  · rintro ⟨p,hp,hl⟩
    have ne : ν W.carrier ≠ 0 := fun h0 => one_ne_zero
      (hp.2.2.2.symm.trans (measure_mono_null (singleton_subset_iff.mpr hp.2.1) h0))
    refine ⟨ne,?_⟩
    rw [Gate.first_single W (selected_first g ne) hp]
    exact hl
  exact fun h => ⟨_,selected_first g h.1,h.2⟩

theorem low_replace {ν : Measure Point} (s : ℝ≥0) (hh : 0 < h) (x : ℝ) {ε : ℝ}
    (he : 0 < ε)
    (g : Good ν (Gate.actualBand α s hh x (show 1 < 1+ε by linarith)).carrier)
    (hz : ν ∈ Gate.beforeLow α s hh x (show 1 < 1+ε by linarith)) :
    let hc := show 1 < 1+ε by linarith
    let W := Gate.actualBand α s hh x hc
    let p := selector ν W.carrier
    Gate.physicalEdit α s hh x hc ν =
      DS5.First.replace ν p (p.1,p.2.1,
        DS5.Marks.raiseMark α ε (p.2.2 / markUnit α h) * markUnit α h) := by
  intro hc W p
  obtain ⟨ne,lo⟩ := (open_low_iff s hh x hc g).mp hz
  have hs := selected_first (W:=W) g ne
  have eq := (Gate.physical_low s hh x hc hs lo).2.2.2
  rw [eq,Gate.rest,Gate.top_single W hs,DS5.First.replace,mul_comm (DS5.Marks.raiseMark _ _ _)]
  rfl

end DotCM.Fields
#check @DotCM.Fields.selected_first
#print axioms DotCM.Fields.selected_first
#check @DotCM.Fields.open_low_iff
#print axioms DotCM.Fields.open_low_iff
#check @DotCM.Fields.low_replace
#print axioms DotCM.Fields.low_replace
