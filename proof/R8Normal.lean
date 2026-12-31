import R8Local
import R8Read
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


theorem scale_time (α : Stable.Index) (s h : ℝ≥0) (x : ℝ) {p : Point} (ht : s < p.1) :
    (scalePoint α s h x p).1 = (Gate.cellTime s h p).toNNReal := by
  change (p.1 - s) / h = (((p.1:ℝ) - s)/h).toNNReal
  rw [← NNReal.coe_sub ht.le,← NNReal.coe_div,Real.toNNReal_coe]

theorem unscale (α : Stable.Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) {p : Point} (ht : s < p.1) :
    let q := scalePoint α s h x p
    0 < q.1 ∧ s + h*q.1 = p.1 ∧ x + Real.sqrt h*q.2.1 = p.2.1 := by
  have hp := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hh)
  change 0 < (p.1-s) / h ∧ s + h * ((p.1-s)/h) = p.1 ∧
    x + Real.sqrt h * ((p.2.1-x)/Real.sqrt h) = p.2.1
  rw [mul_div_cancel₀ _ hh.ne',add_tsub_cancel_of_le ht.le,mul_div_cancel₀ _ hp.ne',add_sub_cancel]
  exact ⟨div_pos (tsub_pos_of_lt ht) hh,rfl,rfl⟩

omit m [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem scale_density (α : Stable.Index) (s : ℝ≥0) (hh : 0 < h) (k x : ℝ)
    (z : Ω → Strong.Cad) (ω : Ω) {p : Point} (ht : s < p.1) :
    let q := scalePoint α s h x p
    (read s h k x z q.1 ω q.2.1 : ℝ) =
      (h:ℝ)^(-k) * (leftDensity (Strong.track z) p.1 ω p.2.1 : ℝ) := by
  intro q
  obtain ⟨hq,he,hy⟩ := unscale α s hh x ht
  rw [← before_at s hh k x z ω hq]
  change (↑((h:ℝ)^(-k)).toNNReal : ℝ) *
    (leftDensity (Strong.track z) (s+h*q.1) ω (x+Real.sqrt h*q.2.1) : ℝ) = _
  rw [Real.coe_toNNReal _ (by positivity),show s + h*q.1 = p.1 from he,
    show x+Real.sqrt h*q.2.1 = p.2.1 from hy]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem normalized_point (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (ω : Ω) {p : Point} (hp : Gate.first (Gate.actualBand α s hh x hc) p (N.N ω))
    (hl : Gate.rank α c (p.2.2 / markUnit α h) < 1/2) :
    let q := scalePoint α s h x p
    let q' := scalePoint α s h x (afterPoint α h c p)
    Gate.sourcePlace N s hh x hc ω = (q.1,q.2.1) ∧
    q.2.1 ∈ Icc (-1/4:ℝ) (1/4) ∧ 0 < q.1 ∧ 0 < q.2.2 ∧ q.2.2 < q'.2.2 ∧
    q'.2.2 = Gate.unrank α c (Gate.rank α c q.2.2 + 1/2) := by
  intro q q'
  obtain ⟨ht,_,ho,_⟩ := point_pos hp hl
  have m := mark_unit_pos α hh
  have e : Gate.sourcePlace N s hh x hc ω = (q.1,q.2.1) := by
    change _ = ((scalePoint α s h x p).1,_)
    rw [Gate.place_at N s hh x hc ω hp hl,scale_time _ _ _ _ ht]
    rfl
  have hy := (Gate.place_in N s hh x hc ω).2
  rw [e] at hy
  have hz : q'.2.2 = Gate.unrank α c (Gate.rank α c q.2.2 + 1/2) := by
    change markUnit α h * Gate.unrank α c (Gate.rank α c q.2.2 + 1/2) / markUnit α h = _
    exact mul_div_cancel_left₀ _ m.ne'
  refine ⟨e,hy,(unscale α s hh x ht).1,div_pos ho m,?_,hz⟩
  rw [hz]
  exact (Gate.physical_low s hh x hc hp hl).1

end DotCM.Fields
#check @DotCM.Fields.scale_time
#print axioms DotCM.Fields.scale_time
#check @DotCM.Fields.unscale
#print axioms DotCM.Fields.unscale
#check @DotCM.Fields.scale_density
#print axioms DotCM.Fields.scale_density
#check @DotCM.Fields.normalized_point
#print axioms DotCM.Fields.normalized_point
