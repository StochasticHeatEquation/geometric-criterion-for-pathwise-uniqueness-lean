import CMStableInput

/-! The one-sided map, unlike the two-sided involution, uses a selector.
The selector need not yet be known before the first mark. At such times
the two possible records have exactly the same past. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified Unified.Local16 G23.JointLaw DotCM.Cells
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {α : Index} {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous] {s h : ℝ≥0} {x c : ℝ}
    {ρ : Measure MarkedData} {r : Strong.Reader MarkedData} {μ : Strong.State}
    {w : MarkedData → ℝ} {L : Set MarkedData} {T : MarkedData → MarkedData}
    {hh : 0 < h} {hc : 1 < c}

theorem upward_restrict (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {ν : Measure Point} (ht : ν (actualBand α s hh x hc).carrier ≠ ∞) (t : ℝ≥0) :
    (if oldMarks t ν ∈ beforeLow α s hh x hc then
      physicalEdit α s hh x hc (oldMarks t ν) else oldMarks t ν) =
    if ν ∈ beforeLow α s hh x hc then oldMarks t (physicalEdit α s hh x hc ν)
    else oldMarks t ν := by
  let B := actualBand α s hh x hc
  by_cases hm : oldMarks t ν ∈ beforeLow α s hh x hc
  · have he : ν ∈ beforeLow α s hh x hc := by
      obtain ⟨p,hp,hr⟩ := hm
      exact ⟨p,((first_seen B ht t).mp hp).1,hr⟩
    rw [ite_eq_left hm,ite_eq_left he]
    exact physical_causal s hh x hc ht t
  rw [ite_eq_right hm]
  split
  · rename_i he
    obtain ⟨p,hp,hr⟩ := he
    have hn : ¬ ∃ q, first B q (oldMarks t ν) := by
      rintro ⟨q,hq⟩
      have eq := first_single B hp ((first_seen B ht t).mp hq).1
      subst q
      exact hm ⟨p,hq,hr⟩
    exact ((act_none B hn (swapAt α h c)).symm.trans (physical_causal s hh x hc ht t))
  rfl

theorem upward_known (p : Prepared N ρ r μ w s hh x hc L T) (t : ℝ≥0) :
    @Measurable _ _ (markPast N t) (markPast N t) (oneWay L T) := by
  obtain ⟨g,mg,hg,ht⟩ := p.config
  intro S hS
  let a := S.indicator (fun _ => (1:ℝ))
  have ma : Measurable[markPast N t] a := measurable_const.indicator hS
  obtain ⟨f,mf,he⟩ := past_read N mg hg ma
  have mn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  have hu := physical_law N s hh x hc
  have md : Measurable (fun ν => if ν ∈ beforeLow α s hh x hc then
      physicalEdit α s hh x hc ν else ν) :=
    hu.measurable.piecewise (beforeLow_meas α s hh x hc) measurable_id
  have hm := mf.comp (md.comp (counts_seen N t))
  have ha : Measurable[Couple.jumpPast N t] (fun ω => a (oneWay L T (fullArray N .all ω))) := by
    apply Strong.meas_mod_null (P:=P) (fun _ => Couple.jumpPast_null N t) hm
    filter_upwards [hg,p.low_exact,ae_of_ae_map mn.aemeasurable ht,
      ae_of_ae_map mn.aemeasurable (hu.quasiMeasurePreserving.ae he),
      ae_of_ae_map mn.aemeasurable he,
      Unified.Theory11.Insertion.window_finite N (actualBand α s hh x hc)] with ω h1 hl h2 h3 h4 h5
    change f (if oldMarks t (N.N ω) ∈ beforeLow α s hh x hc then
      physicalEdit α s hh x hc (oldMarks t (N.N ω)) else oldMarks t (N.N ω)) = _
    rw [upward_restrict s hh x hc h5,oneWay,if_congr hl rfl rfl,h1,Function.comp_apply,h2]
    split
    · exact h3.symm
    exact h4.symm
  have mlt : Measurable (oneWay L T) := p.law.measurable.piecewise p.low_known.1 measurable_id
  refine ⟨mlt hS.1,?_⟩
  change MeasurableSet[Couple.jumpPast N t] (fullArray N .all ⁻¹' (oneWay L T ⁻¹' S))
  have e : fullArray N .all ⁻¹' (oneWay L T ⁻¹' S) =
      (fun ω => a (oneWay L T (fullArray N .all ω))) ⁻¹' {1} := by
    ext ω
    by_cases h : oneWay L T (fullArray N .all ω) ∈ S <;> simp [a,indicator,h]
  rw [e]
  exact ha (measurableSet_singleton _)

end DotCM.Gate
#check @DotCM.Gate.upward_restrict
#print axioms DotCM.Gate.upward_restrict
#check @DotCM.Gate.upward_known
#print axioms DotCM.Gate.upward_known
