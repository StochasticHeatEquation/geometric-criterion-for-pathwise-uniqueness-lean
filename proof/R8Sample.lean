import R8Core
import R8Normal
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


theorem upper_sample (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (e : Gate.Prepared N ρ r μ w s hh x hc L T) (k : ℝ) :
    let v := read s h k x (upperReader N r μ L T)
    ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
      ∀ p, Gate.first (Gate.actualBand α s hh x hc) p (N.N ω) →
        Gate.rank α c (p.2.2 / markUnit α h) < 1/2 →
        let q := scalePoint α s h x p
        q.2.1 ∈ Icc (-1/4:ℝ) (1/4) ∧ Gate.ordinaryAt N r μ w h k (ω,p) = (v q.1 ω q.2.1 : ℝ) := by
  intro v
  filter_upwards [past_at_point N (b:=b) ha hr e] with ω he hw p hp hl q
  refine ⟨(normalized_point N s hh x hc ω hp hl).2.1,?_⟩
  have eq := scale_density α s hh k x (upperReader N r μ L T) ω (point_pos hp hl).1
  rw [he.2 p hp] at eq
  apply Eq.trans _ eq.symm
  simp only [Gate.ordinaryAt,ite_eq_left hw]
  rfl

theorem active_sample (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (e : Gate.Prepared N ρ r μ w s hh x hc L T) (k : ℝ)
    (hA : Icc (-(1/4):ℝ) (1/4) ⊆ (zoomFixed b hh k x).A) :
    let v := read s h k x (upperReader N r μ L T)
    ∀ᵐ ω ∂P, 0 < w (fullArray N .all ω) →
      ∀ p, Gate.first (Gate.actualBand α s hh x hc) p (N.N ω) →
        Gate.rank α c (p.2.2 / markUnit α h) < 1/2 →
        let q := scalePoint α s h x p
        q.2.1 ∈ (zoomFixed b hh k x).A ∧ Gate.ordinaryAt N r μ w h k (ω,p) = (v q.1 ω q.2.1 : ℝ) := by
  intro v
  filter_upwards [upper_sample N (b:=b) ha hr e k] with ω hω hw p hp hl
  obtain ⟨hy,eq⟩ := hω hw p hp hl
  exact ⟨hA (by rw [← neg_div]; exact hy),eq⟩

end DotCM.Fields
#check @DotCM.Fields.upper_sample
#print axioms DotCM.Fields.upper_sample
#check @DotCM.Fields.active_sample
#print axioms DotCM.Fields.active_sample
