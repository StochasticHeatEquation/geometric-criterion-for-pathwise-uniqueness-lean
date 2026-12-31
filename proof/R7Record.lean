import R7Law
import R7Integral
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


omit [F.IsComplete P] [F.IsRightContinuous] in
theorem canonical_ae {p : Sample α → Prop} (hp : ∀ᵐ z ∂probLaw α, p z) :
    ∀ᵐ ν ∂P.map N.N, p ν := by
  rw [configuration_law N (driver α)]
  change ∀ᵐ ν ∂(probLaw α).map (DS5.Config.N α), p ν
  rw [(DS5.Config.N_preserving α).map_eq]
  exact hp

def picked (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ω : Ω) : Sample α :=
  by
    classical
    exact if N.N ω ∈ Gate.beforeLow α s hh x hc then
      Gate.physicalEdit α s hh x hc (N.N ω) else N.N ω

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem picked_in (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) {ω : Ω}
    (e : N.N ω ∈ Gate.beforeLow α s hh x hc) :
    picked N s hh x hc ω = (show Sample α from Gate.physicalEdit α s hh x hc (N.N ω)) := by
  classical
  exact ite_eq_left e

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem picked_out (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) {ω : Ω}
    (e : N.N ω ∉ Gate.beforeLow α s hh x hc) :
    picked N s hh x hc ω = (show Sample α from N.N ω) := by
  classical
  exact ite_eq_right e

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem picked_ae (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    PreservesAE P (probLaw α) (picked N s hh x hc) := by
  intro p hp
  have h0 := canonical_ae N hp
  have h1 := (Gate.physical_law N s hh x hc).quasiMeasurePreserving.ae h0
  have mn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  filter_upwards [ae_of_ae_map mn.aemeasurable h0,ae_of_ae_map mn.aemeasurable h1] with ω e f
  by_cases hz : N.N ω ∈ Gate.beforeLow α s hh x hc
  · rw [picked_in N s hh x hc hz]
    exact f
  · rw [picked_out N s hh x hc hz]
    exact e

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem canonical_record (p : Gate.Prepared N ρ r μ w s hh x hc L T)
    (hD : MeasurePreserving (fullArray (driver α) .all) (probLaw α) ρ)
    {g : Measure Point → MarkedData} (mg : Measurable g)
    (hg : fullArray N .all =ᵐ[P] g ∘ N.N) :
    fullArray (driver α) .all =ᵐ[probLaw α] g ∘ (driver α).N := by
  obtain ⟨f,mf,hf⟩ := recover_fullArray N .all
  have mn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have e : ∀ᵐ ν ∂P.map N.N, g ν = f (Gate.codes α ν) := by
    apply (ae_map_iff mn.aemeasurable (measurableSet_eq_fun mg (mf.comp (Gate.codes_meas α)))).mpr
    filter_upwards [hg,hf,Gate.codes_read N] with ω a b c
    exact a.symm.trans (b.trans (congrArg f c.symm))
  rw [configuration_law N (driver α)] at e
  have u : ∀ᵐ z ∂ρ, z = f z.2 := by
    rw [← p.original.map_eq]
    exact (ae_map_iff p.original.measurable.aemeasurable
      (measurableSet_eq_fun measurable_id (mf.comp measurable_snd))).mpr hf
  filter_upwards [hD.quasiMeasurePreserving.ae u,
    ae_of_ae_map (DS5.Config.N_meas α).aemeasurable e,Gate.codes_read (driver α)] with ω z i j
  exact z.trans ((congrArg f j.symm).trans i.symm)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem picked_record (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) :
    ∀ᵐ ω ∂P, fullArray (driver α) .all (picked N s hh x hc ω) =
      Gate.oneWay L T (fullArray N .all ω) := by
  obtain ⟨g,mg,hg,ht⟩ := p.config
  have mn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have sol := Strong.realize_marked (driver α) μ (b:=b) ha hr
  have hD := (Strong.marked_original_map (b:=b) sol hr).1
  have h := canonical_record N p hD mg hg
  filter_upwards [picked_ae N s hh x hc h,p.low_exact,hg,ae_of_ae_map mn.aemeasurable ht]
    with ω e z i j
  rw [e,Function.comp_apply,DS5.Config.same]
  unfold Gate.oneWay
  by_cases hz : fullArray N .all ω ∈ L
  · rw [ite_eq_left hz,picked_in N s hh x hc (z.mp hz),i]
    exact j.symm
  · rw [ite_eq_right hz,picked_out N s hh x hc (mt z.mpr hz),i]
    rfl

end DotCM.Fields
#check @DotCM.Fields.canonical_ae
#print axioms DotCM.Fields.canonical_ae
#check @DotCM.Fields.picked_in
#print axioms DotCM.Fields.picked_in
#check @DotCM.Fields.picked_out
#print axioms DotCM.Fields.picked_out
#check @DotCM.Fields.picked_ae
#print axioms DotCM.Fields.picked_ae
#check @DotCM.Fields.canonical_record
#print axioms DotCM.Fields.canonical_record
#check @DotCM.Fields.picked_record
#print axioms DotCM.Fields.picked_record
