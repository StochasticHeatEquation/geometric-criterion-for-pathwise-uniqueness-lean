import R7Record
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


open Zoom.Jump (markUnit)
def afterPoint (a : Stable.Index) (h : ℝ≥0) (c : ℝ) (p : Point) : Point :=
  (p.1,p.2.1,markUnit a h * Gate.unrank a c (Gate.rank a c (p.2.2 / markUnit a h) + 1/2))

def editEffect (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (g : Ω × Point → ℝ) (t : ℝ≥0) (ω : Ω) :=
  Gate.sample N s hh x hc
    (fun z => if z.2.1 ≤ t then g (z.1,afterPoint α h c z.2) - g z else 0) 0 ω

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem effect_value (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (g : Ω × Point → ℝ)
    (ω : Ω) {p : Point} (hp : Gate.first (Gate.actualBand α s hh x hc) p (N.N ω))
    (hl : Gate.rank α c (p.2.2 / markUnit α h) < 1/2) (t : ℝ≥0) :
    editEffect N s hh x hc g t ω =
      if p.1 ≤ t then g (ω,afterPoint α h c p) - g (ω,p) else 0 :=
  Gate.sample_eq N s hh x hc _ 0 ω hp hl

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem effect_out (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (g : Ω × Point → ℝ)
    (ω : Ω) (hz : N.N ω ∉ Gate.beforeLow α s hh x hc) (t : ℝ≥0) :
    editEffect N s hh x hc g t ω = 0 := by
  simp [editEffect,Gate.sample,hz]

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem picked_replaced (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (g : Ω × Point → ℝ) :
    Replaced N (driver α) (picked N s hh x hc) g (editEffect N s hh x hc g) := by
  refine ae_of_all _ fun ω => ?_
  by_cases hz : N.N ω ∈ Gate.beforeLow α s hh x hc
  · obtain ⟨p,hp,hl⟩ := hz
    obtain ⟨_,_,e,j⟩ := Gate.physical_low s hh x hc hp hl
    refine Or.inr ⟨p,afterPoint α h c p,rfl,?_,effect_value N s hh x hc g ω hp hl⟩
    rw [picked_in N s hh x hc ⟨p,hp,hl⟩]
    change Gate.physicalEdit α s hh x hc (N.N ω) + _ = _
    rw [j]
    exact (add_right_comm _ _ _).trans (congrArg (· + Measure.dirac (afterPoint α h c p)) e.symm)
  · refine Or.inl ⟨?_,effect_out N s hh x hc g ω hz⟩
    rw [picked_out N s hh x hc hz]
    rfl

theorem pull_compensated (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {g : Ω × Point → ℝ} {f : Sample α × Point → ℝ} {I : ℝ≥0 → Sample α → ℝ}
    (hi : Compensated (driver α) f I)
    (e : ∀ᵐ ω ∂P, ∀ p, f (picked N s hh x hc ω,p) = g (ω,p)) (hp : MarkedPredictable F g) :
    ∃ J, Compensated N g J ∧ ∀ᵐ ω ∂P, ∀ t,
      I t (picked N s hh x hc ω) = J t ω + editEffect N s hh x hc g t ω :=
  edited_exists (picked_ae N s hh x hc) (picked_replaced N s hh x hc g) e hi hp

end DotCM.Fields
#check @DotCM.Fields.effect_value
#print axioms DotCM.Fields.effect_value
#check @DotCM.Fields.effect_out
#print axioms DotCM.Fields.effect_out
#check @DotCM.Fields.picked_replaced
#print axioms DotCM.Fields.picked_replaced
#check @DotCM.Fields.pull_compensated
#print axioms DotCM.Fields.pull_compensated
