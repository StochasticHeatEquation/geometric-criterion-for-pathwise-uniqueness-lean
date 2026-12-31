import Unified.DotTakeover.ContinuumDC.Original

/-! The same inequality on the canonical arrays of strong-regularization.
Both starting states are evaluated at exactly the same array. This uses
the actual common-input constructions for zero and nonzero starts alike. -/

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {d : Driver P F a} {b : Fixed a}
    {μ ν : State} {X Y : Paths.Process Ω} {u w : Paths.Field Ω}
    {v : ℝ≥0}

open ProbabilityTheory
open Local16.Strong (Reader Laws RepresentsFamily)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord)
open Group17.StableArray (fullArray)
attribute [local instance] SHEUnified.R2B.weak_borel
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} {f : Reader E}

def atTime (f : Reader E) (μ : State) (v : ℝ≥0) (z : E) : State := (f (μ,z)).val v

theorem atTime_measurable (hf : Measurable f) (μ : State) (v : ℝ≥0) :
    Measurable (atTime f μ v) :=
  (hf.comp (measurable_const.prodMk measurable_id)).subtypeVal.eval

def ReaderBound (ρ : Measure E) (f : Reader E) (μ ν : State) (v : ℝ≥0)
    (g : ℝ →ᵇ ℝ) (ψ : State →ᵇ ℝ) : Prop :=
  Integrable (fun z => ψ (atTime f μ v z)) ρ ∧
  Integrable (fun z => increment g (atTime f (μ+ν) v z) (atTime f μ v z) *
    ψ (atTime f μ v z)) ρ ∧
  (∫ z, increment g (atTime f (μ+ν) v z) (atTime f μ v z) * ψ (atTime f μ v z) ∂ρ) ≤
    (∫ z, ∫ y, heatKernel v (y-z) * g y ∂volume ∂ν.toMeasure) *
      ∫ z, ψ (atTime f μ v z) ∂ρ

theorem read_original
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v)
    {r : Ω → E} (hr : MeasurePreserving r P ρ) (hf : Measurable f)
    (ex : ∀ᵐ ω ∂P, ∀ t, (f (μ+ν,r ω)).val t = X t ω)
    (ey : ∀ᵐ ω ∂P, ∀ t, (f (μ,r ω)).val t = Y t ω)
    (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) (ψ : State →ᵇ ℝ)
    (hψ : ∀ η, 0 ≤ ψ η) (hd : decrease ψ) : ReaderBound ρ f μ ν v g ψ := by
  let L (z : E) := ψ (atTime f μ v z)
  let H (z : E) := increment g (atTime f (μ+ν) v z) (atTime f μ v z) * L z
  have ml : Measurable L := ψ.continuous.measurable.comp (atTime_measurable hf μ v)
  have mo : Measurable (observe g) :=
    (FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id g).measurable
  have mh : Measurable H :=
    ((mo.comp (atTime_measurable hf (μ+ν) v)).sub (mo.comp (atTime_measurable hf μ v))).mul ml
  have el : (fun ω => ψ (Y v ω)) =ᵐ[P] L ∘ r := ey.mono fun _ e => congrArg ψ (e v).symm
  have eh : (fun ω => increment g (X v ω) (Y v ω) * ψ (Y v ω)) =ᵐ[P] H ∘ r := by
    filter_upwards [ex,ey] with ω e₁ e₂
    simp only [Function.comp_apply,H,L,atTime,e₁ v,e₂ v]
  obtain ⟨il,ih,h⟩ := continuum_pair hx hy hv g hg ψ hψ hd
  refine ⟨(hr.integrable_comp ml.aestronglyMeasurable).mp (il.congr el),
    (hr.integrable_comp mh.aestronglyMeasurable).mp (ih.congr eh),?_⟩
  rw [integral_congr_ae el, integral_congr_ae eh] at h
  change (∫ z, H z ∂ρ) ≤ _ * ∫ z, L z ∂ρ
  rw [← hr.map_eq, integral_map hr.measurable.aemeasurable mh.aestronglyMeasurable,
    integral_map hr.measurable.aemeasurable ml.aestronglyMeasurable]
  exact h

theorem white_reader {b : Fixed 2}
    {ρ : Measure WhiteData} {K : Laws WhiteData} [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f)
    (μ ν : State) (hv : 0 < v) (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z)
    (ψ : State →ᵇ ℝ) (hψ : ∀ η, 0 ≤ ψ η) (hd : decrease ψ) :
    ReaderBound ρ f μ ν v g ψ := by
  obtain ⟨_,⟨ha,_⟩,_⟩ := hf.law μ
  let M : Bool → State := fun i => if i then μ+ν else μ
  obtain ⟨S,_,W,Z,q,hz,_⟩ := Local16.Strong.white_common M b ha
  obtain ⟨hr,ex⟩ := Local16.Strong.white_original (b:=b) (hz true) hf
  have ey := (Local16.Strong.white_original (b:=b) (hz false) hf).2
  exact read_original (μ:=μ) (ν:=ν) (X:=Z true) (Y:=Z false) (u:=q true) (w:=q false)
    (d:=.white W) (b:=b) (hz true) (hz false) hv hr hf.measurable ex ey g hg ψ hψ hd

theorem marked_reader {δ : Stable.Index} {b : Fixed δ.val}
    {ρ : Measure MarkedData} {K : Laws MarkedData} [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f)
    (μ ν : State) (hv : 0 < v) (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z)
    (ψ : State →ᵇ ℝ) (hψ : ∀ η, 0 ≤ ψ η) (hd : decrease ψ) :
    ReaderBound ρ f μ ν v g ψ := by
  obtain ⟨_,⟨ha,_⟩,_⟩ := hf.law μ
  let M : Bool → State := fun i => if i then μ+ν else μ
  obtain ⟨S,_,D,Z,q,hz,_⟩ := Local16.Strong.marked_common M δ b ha
  obtain ⟨hr,ex⟩ := Local16.Strong.marked_original_map (b:=b) (hz true) hf
  have ey := (Local16.Strong.marked_original_map (b:=b) (hz false) hf).2
  exact read_original (μ:=μ) (ν:=ν) (X:=Z true) (Y:=Z false) (u:=q true) (w:=q false)
    (d:=.marked D) (b:=b) (hz true) (hz false) hv hr hf.measurable ex ey g hg ψ hψ hd

end Unified.Theory12.ContinuumDC
