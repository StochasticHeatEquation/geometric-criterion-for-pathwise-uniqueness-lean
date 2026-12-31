import R10Switch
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

open SHEClosed.Actual.Tight.Series (MarkedPath)
open DS5.First (selector)
open scoped Classical

def sourceSize (N : MarkedPRM α P F) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    (V : Ω → ℝ) (k ξ γ : ℝ) (Y : Paths.Process Ω) (z : Ω) : ℝ :=
  let W := Gate.actualBand α s hh x (show 1 < 1+ε by linarith)
  let p := selector (N.N z) W.carrier
  let a := p.2.2/markUnit α h
  if 0 < V z ∧ N.N z W.carrier ≠ 0 ∧ DS5.Marks.cdf α ε a < 1/2 then
    Gate.active ξ γ ((h:ℝ)^(-k)*(leftDensity Y p.1 z p.2.1 : ℝ)) *
      (DS5.Marks.raiseMark α ε a - a)
  else 0

theorem source_formula_at (s : ℝ≥0) (hh : 0 < h) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    (ξ k γ : ℝ) {V : Ω → ℝ}
    (e : V =ᵐ[P] w ∘ fullArray N .all)
    (ev : ∀ᵐ z ∂P, ∀ t, (r (μ,fullArray N .all z)).val t = Y t z) :
    let hc := show 1 < 1+ε by linarith
    let f := Gate.ordinaryAt N r μ w h k
    ∀ᵐ z ∂P, sourceSize N s hh x he V k ξ γ Y z =
      Gate.changedMass α (1+ε) ξ γ (Gate.sample N s hh x hc f 0)
        (Gate.markAt N s hh x hc) z := by
  intro hc f
  let W := Gate.actualBand α s hh x hc
  let X := fun t z => Gate.atState r μ t (fullArray N .all z)
  filter_upwards [e,ev,DS5.First.samples N W] with z ew hx g
  have hv : V z = w (fullArray N .all z) := ew
  have hX : (fun t => X t z) = fun t => Y t z := funext hx
  let p := selector (N.N z) W.carrier
  have hv' : leftDensity X p.1 z p.2.1 = leftDensity Y p.1 z p.2.1 := by
    simp only [leftDensity,hX]
  have sf := Gate.source_formula N s hh x hc f ξ γ z
  have eq := open_low_iff s hh x hc g
  by_cases hz : N.N z ∈ Gate.beforeLow α s hh x hc
  · obtain ⟨ne,lo⟩ := eq.mp hz
    rw [sf.2 p (selected_first (W:=W) g ne) lo]
    by_cases hp : 0 < V z
    · have ha : 0 < w (fullArray N .all z) := hv ▸ hp
      have ef : f (z,p) = (h:ℝ)^(-k)*(leftDensity Y p.1 z p.2.1 : ℝ) := by
        rw [← hv']
        simp only [f,Gate.ordinaryAt,ite_eq_left ha]
        rfl
      rw [ef]
      exact ite_eq_left (show 0 < V z ∧ N.N z W.carrier ≠ 0 ∧
        DS5.Marks.cdf α ε (p.2.2 / markUnit α h) < 1/2 from ⟨hp,ne,lo⟩)
    have ha : ¬0 < w (fullArray N .all z) := hv ▸ hp
    simp [sourceSize,hp,f,Gate.ordinaryAt,ha,Gate.active]
  rw [sf.1 hz]
  have hn : ¬ (0 < V z ∧ N.N z W.carrier ≠ 0 ∧
      DS5.Marks.cdf α ε (p.2.2 / markUnit α h) < 1/2) := fun m => hz (eq.mpr m.2)
  exact ite_eq_right hn

end DotCM.Fields
#check @DotCM.Fields.source_formula_at
#print axioms DotCM.Fields.source_formula_at
