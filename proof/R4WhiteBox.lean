import R4Box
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
variable [IsProbabilityMeasure P] (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ : ℝ} {ρ : Measure WhiteData} [IsProbabilityMeasure ρ] {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {r : Strong.Reader WhiteData} {s h : ℝ≥0} {x : ℝ} {w : WhiteData → ℝ}

theorem white_box (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (hh : 0 < h) (mw : Measurable[arrayPast W s] w) (k : ℝ) :
    let Z := whiteRecord W
    let D := edit (physical s h x) ∘ Z
    let z := fun e => r (μ,e)
    let A := {ω | 0 < w (Z ω)}
    let V := newWhite W s
    let g := initialAt W r μ s
    let C := atCut (physical s h x) (physical_bounds s hh x).2.1
    let X₀ := fun t ω => solution r (g ω) (Couple.whiteCode V ω) t
    let Y₀ := translated V g (solution r) C
    (∀ᵐ ω ∂P, ω ∈ A → Order s (z ∘ Z) (z ∘ D) ω) →
    ∀ᵐ ω ∂P, ∀ᵐ q ∂boxLaw, atZoom W w h k x X₀ (ω,q) ≤ atZoom W w h k x Y₀ (ω,q) := by
  intro Z D z A V g C X₀ Y₀ ho
  have sol := Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hr
  have mZ : MeasurePreserving Z P (P.map Z) := ⟨white_meas W,rfl⟩
  have mD := (edit_qmp W (physical s h x) (physical_bounds s hh x).1).comp
    mZ.quasiMeasurePreserving
  have hd : Adapted F (Strong.track (z ∘ D)) := by
    intro t
    exact ((state_known W hξ hγ hr μ t).comp (edit_past W t (physical s h x))).comp (array_known W t)
  have hl := left_law mZ.measurable (z:=z)
    (hr.measurable.comp measurable_prodMk_left) sol.data.leftDensity
  have hq := read_order s hh k x (z:=z ∘ Z) sol.data.adapted hd sol.data.leftDensity (left_pull mD hl) ho
  have mf := both_meas W hξ hγ hr μ s hh mw k x
  filter_upwards [hq,from_same_start W hξ hγ hr μ (physical s h x)
      (physical_bounds s hh x).1 (physical_bounds s hh x).2.1] with ω hω he
  apply on_box (measurableSet_le (mf.1.comp (measurable_prodMk_left (x:=ω)))
    (mf.2.comp (measurable_prodMk_left (x:=ω))))
  have e1 : (fun t => X₀ t ω) = fun t => cut s (z ∘ Z) t ω := funext fun t => (he.2 t).1.symm
  have e2 : (fun t => Y₀ t ω) = fun t => cut s (z ∘ D) t ω := funext fun t => (he.2 t).2.symm
  filter_upwards [hω] with t ht
  by_cases hw : 0 < w (whiteRecord W ω)
  · filter_upwards [ht hw] with y hy
    change read s h k x (z ∘ Z) t.toNNReal ω y ≤ read s h k x (z ∘ D) t.toNNReal ω y at hy
    have hi := NNReal.coe_le_coe.mpr hy
    simp only [read,Zoom.field,NNReal.coe_mul,Real.coe_toNNReal _ (by positivity :
      0 ≤ (h:ℝ)^(-k)),leftDensity] at hi
    change atZoom W w h k x X₀ (ω,(t.toNNReal,y)) ≤ atZoom W w h k x Y₀ (ω,(t.toNNReal,y))
    simpa only [atZoom,ite_eq_left hw,leftDensity,e1,e2] using hi
  filter_upwards with y
  simp [atZoom,hw]

end DotCM.Fields
#check @DotCM.Fields.white_box
#print axioms DotCM.Fields.white_box
