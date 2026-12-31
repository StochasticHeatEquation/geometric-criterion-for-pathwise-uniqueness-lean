import R7Reader
import R7Atom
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
open SHEUnified.Group22.PathReader (samples previous reader fromPath)
open DotCM.Cells

open TopologicalSpace
theorem past_scalar (p : Gate.Prepared N ρ r μ w s hh x hc L T) (t : ℝ≥0)
    {X : MarkedData → ℝ} (mx : Measurable[Gate.markPast N t] X) :
    let Z := fullArray N .all
    ∀ᵐ ω ∂P, (∀ y, Gate.first (Gate.actualBand α s hh x hc) y (N.N ω) → t < y.1) →
      X (Gate.oneWay L T (Z ω)) = X (Z ω) := by
  intro Z
  obtain ⟨g,mg,hg,ht⟩ := p.config
  obtain ⟨f,_,he⟩ := Gate.past_read N mg hg mx
  have mn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have hu := Gate.physical_law N s hh x hc
  filter_upwards [hg,p.low_exact,ae_of_ae_map mn.aemeasurable ht,
    ae_of_ae_map mn.aemeasurable (hu.quasiMeasurePreserving.ae he),
    ae_of_ae_map mn.aemeasurable he] with ω e l i j k
  intro h
  by_cases hn : Z ω ∈ L
  · obtain ⟨y,hy,hl⟩ := l.mp hn
    have hn' : oldMarks t (N.N ω) ∉ Gate.beforeLow α s hh x hc := by
      rintro ⟨z,hz,_⟩
      obtain ⟨hz',hz''⟩ := (Gate.first_seen _ hy.1 t).mp hz
      exact (h z hz').not_ge hz''
    have ho := Gate.upward_restrict s hh x hc hy.1 t
    rw [ite_eq_right hn',ite_eq_left (l.mp hn)] at ho
    rw [Gate.oneWay,ite_eq_left hn]
    change X (T (fullArray N .all ω)) = X (fullArray N .all ω)
    rw [e,Function.comp_apply,i]
    exact j.trans ((congrArg f ho.symm).trans k.symm)
  · rw [Gate.oneWay,ite_eq_right hn]

theorem past_equal (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (t : ℝ≥0) :
    let X := Gate.atState r μ t
    let Z := fullArray N .all
    ∀ᵐ ω ∂P, (∀ y, Gate.first (Gate.actualBand α s hh x hc) y (N.N ω) → t < y.1) →
      X (Gate.oneWay L T (Z ω)) = X (Z ω) := by
  intro X Z
  have mx := Gate.state_known N (b:=b) ha hr μ t
  let A := TopologicalSpace.countableBasis Strong.State
  have ma := TopologicalSpace.isBasis_countableBasis Strong.State
  have he (U : Set Strong.State) (hU : U ∈ A) :
      ∀ᵐ ω ∂P, (∀ y, Gate.first (Gate.actualBand α s hh x hc) y (N.N ω) → t < y.1) →
        (X (Gate.oneWay L T (Z ω)) ∈ U ↔ X (Z ω) ∈ U) := by
    let χ := (X ⁻¹' U).indicator (fun _ => (1:ℝ))
    have mχ : Measurable[Gate.markPast N t] χ :=
      measurable_const.indicator (mx (ma.isOpen hU).measurableSet)
    filter_upwards [past_scalar N p t mχ] with ω hw h
    have e := hw h
    change χ (Gate.oneWay L T (Z ω)) = χ (Z ω) at e
    by_cases hu : X (Gate.oneWay L T (Z ω)) ∈ U <;> by_cases hv : X (Z ω) ∈ U <;>
      simp [χ,hu,hv] at e ⊢
  filter_upwards [(ae_ball_iff (TopologicalSpace.countable_countableBasis Strong.State)).mpr he]
    with ω hw h
  by_contra hn
  obtain ⟨U,hU,hx,hsub⟩ := ma.exists_subset_of_mem_open
    (show X (Gate.oneWay L T (Z ω)) ∈ {X (Z ω)}ᶜ from hn) isClosed_singleton.isOpen_compl
  exact hsub ((hw U hU h).mp hx) rfl

theorem past_at_point (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    let z := fun ω => r (μ,fullArray N .all ω)
    let z' := upperReader N r μ L T
    ∀ᵐ ω ∂P, (z' ω).val s = (z ω).val s ∧
      ∀ y, Gate.first (Gate.actualBand α s hh x hc) y (N.N ω) →
        leftDensity (Strong.track z') y.1 ω = leftDensity (Strong.track z) y.1 ω := by
  intro z z'
  have H := past_equal N (b:=b) ha hr p
  filter_upwards [H s,ae_all_iff.mpr (fun i => H (denseSeq ℝ i).toNNReal)] with ω e m
  constructor
  · exact e fun _ hy => (lt_add_of_pos_right s
      (show 0 < h/4 by positivity)).trans_le hy.2.1.1.1
  intro y hy
  change fromPath y.1 (z' ω).val = fromPath y.1 (z ω).val
  apply congrArg SHEUnified.Group22.PathReader.reader
  funext k
  have hp : ∃ n, previous y.1 k = denseSeq ℝ n := by unfold previous; exact ⟨_,rfl⟩
  obtain ⟨n,hn⟩ := hp
  simp only [samples,hn]
  split
  · rename_i h
    exact m n fun a ha => by rw [Gate.first_single _ ha hy]; exact h
  · rfl

end DotCM.Fields
#check @DotCM.Fields.past_scalar
#print axioms DotCM.Fields.past_scalar
#check @DotCM.Fields.past_equal
#print axioms DotCM.Fields.past_equal
#check @DotCM.Fields.past_at_point
#print axioms DotCM.Fields.past_at_point
