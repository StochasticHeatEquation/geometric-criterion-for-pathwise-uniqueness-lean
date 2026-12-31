import Unified.AbsorbedSpectral.Scale
import Actual.Density
import Actual.Ball
import Actual.Weak

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (density)
open SHEClosed.Actual
open Local17 Local17.Physical
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
  {X : Paths.Process Ω} {T : ℝ≥0}

/-- The already formalized heat-mollification profile at the actual
deterministic cut of the rescaled full path, positive at every sample. -/
def cutField (X : Paths.Process Ω) (ht : 0 < T) (a : Ω) (x : ℝ) : ℝ :=
  (profile X ht x a : ℝ)

theorem cutField_past (ha : Adapted F X) (ht : 0 < T) :
    Measurable[(F T).prod (borel ℝ)] (Function.uncurry (cutField X ht)) := by
  have hm : Measurable[(borel ℝ).prod (F T)] (Function.uncurry (profile X ht)) :=
    profile_measurable ha ht
  have hx : Measurable[(F T).prod (borel ℝ), (borel ℝ).prod (F T)]
      (Prod.swap : Ω × ℝ → ℝ × Ω) :=
    @measurable_swap Ω ℝ (F T) (borel ℝ)
  have h := hm.comp hx
  exact NNReal.continuous_coe.measurable.comp h

theorem cutField_repr (ha : Adapted F X) (ht : 0 < T)
    (h : ∀ᵐ a ∂P, (X T a : Measure ℝ) = Paths.densityMeasure (fun x => profile X ht x a)) :
    ∀ᵐ a ∂P, (X T a : Measure ℝ) = density (cutField X ht a) ∧
      Integrable (cutField X ht a) ∧ 0 ≤ᵐ[volume] cutField X ht a := by
  have hm : Measurable (Function.uncurry (profile X ht)) :=
    (profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  filter_upwards [h] with a he
  have mp : Measurable (fun x => profile X ht x a) :=
    hm.comp (f:=fun x : ℝ => (x,a)) (measurable_id.prodMk measurable_const)
  have eq : density (cutField X ht a) = Paths.densityMeasure (fun x => profile X ht x a) := by
    simp only [density,cutField,Paths.densityMeasure,ENNReal.ofReal_coe_nnreal]
  exact ⟨he.trans eq.symm,SHEClosed.Actual.density_integrable (X T a) mp he,
    ae_of_all _ fun _ => NNReal.coe_nonneg _⟩

variable {i : Option Stable.Index} {γ : ℝ}
attribute [local instance] RawPair.m RawPair.pr RawPair.rc RawPair.ic
theorem raw_cut_density (w : RawPair.{v} i γ) {r : ℝ≥0} (hr : 0 < r) :
    ∃ g h : w.Ω → ℝ → ℝ,
      Measurable[(w.F r).prod (borel ℝ)] (Function.uncurry g) ∧
      Measurable[(w.F r).prod (borel ℝ)] (Function.uncurry h) ∧
      (∀ᵐ a ∂w.P, (w.X r a : Measure ℝ) = density (g a) ∧
        Integrable (g a) ∧ 0 ≤ᵐ[volume] g a) ∧
      (∀ᵐ a ∂w.P, (w.U r a : Measure ℝ) = density (h a) ∧
        Integrable (h a) ∧ 0 ≤ᵐ[volume] h a) := by
  refine ⟨cutField w.X hr,cutField w.U hr,?_,?_,?_,?_⟩
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := w.common
    exact cutField_past hx.paths.adapted hr
  | some a =>
    obtain ⟨D,hx,hy⟩ := w.common
    exact cutField_past hx.paths.adapted hr
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := w.common
    exact cutField_past hy.paths.adapted hr
  | some a =>
    obtain ⟨D,hx,hy⟩ := w.common
    exact cutField_past hy.paths.adapted hr
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := w.common
    exact cutField_repr hx.paths.adapted hr (gaussian_density hx hr)
  | some a =>
    obtain ⟨D,hx,hy⟩ := w.common
    exact cutField_repr hx.paths.adapted hr (stable_density hx hr)
  cases i with
  | none =>
    obtain ⟨W,hx,hy⟩ := w.common
    exact cutField_repr hy.paths.adapted hr (gaussian_density hy hr)
  | some a =>
    obtain ⟨D,hx,hy⟩ := w.common
    exact cutField_repr hy.paths.adapted hr (stable_density hy hr)

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.raw_cut_density
