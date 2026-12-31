import Actual.JointInput
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual.PathSpace
open Limit

open scoped symmDiff
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω}

theorem dist_meas {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] {f : Ω → E} (hf : ∀ y, Measurable fun x => edist (f x) y) :
    Measurable f := by
  apply measurable_of_isOpen
  intro U hU
  choose ε he hsub using (fun x : U => EMetric.isOpen_iff.mp hU x.val x.property)
  let V := fun x : U => Metric.eball x.val (ε x)
  obtain ⟨s,hs,hu⟩ := (HereditarilyLindelofSpace.isLindelof U).elim_countable_subcover V
    (fun _ => Metric.isOpen_eball) (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,Metric.mem_eball_self (he _)⟩)
  have heq : U = ⋃ x ∈ s, V x := Subset.antisymm hu (iUnion₂_subset fun x _ => hsub x)
  rw [heq,preimage_iUnion₂]
  exact MeasurableSet.biUnion hs fun x _ => measurableSet_lt (hf x.val) (measurable_const (a:=ε x))

include F in
theorem meas_ae [F.IsComplete P] {E : Type*} [MeasurableSpace E] {f g : Ω → E}
    (hg : Measurable g) (he : f =ᵐ[P] g) : Measurable f := by
  intro U hU
  have hs : (f ⁻¹' U) =ᵐ[P] (g ⁻¹' U) := he.mono fun ω hw => by simp [hw]
  have h : MeasurableSet ((g ⁻¹' U) ∆ (f ⁻¹' U)) := F.le 0 _
    (Filtration.IsComplete.measurableSet_of_null (measure_symmDiff_eq_zero_iff.mpr hs.symm) _)
  exact (hg hU).symmDiff h |>.congr (symmDiff_symmDiff_cancel_left _ _)

theorem lp_meas [F.IsComplete P] {p : ℝ≥0∞} [Fact (1 ≤ p)] {n : ℕ}
    [MeasurableSpace (Lp ℝ p (Clock.spaceTime n))] [BorelSpace (Lp ℝ p (Clock.spaceTime n))]
    [SecondCountableTopology (Lp ℝ p (Clock.spaceTime n))]
    {f : Ω → Lp ℝ p (Clock.spaceTime n)} (hp : p ≠ 0) (hp' : p ≠ ∞)
    (hv : Paths.PredictableField F.predictable v)
    (he : ∀ᵐ ω ∂P, (f ω : Plane → ℝ) =ᵐ[Clock.spaceTime n] value (slices v ω)) :
    Measurable f := by
  apply dist_meas
  intro y
  have hm : Measurable (fun z : Ω × Plane => value (slices v z.1) z.2 - y z.2) :=
    (NNReal.continuous_coe.measurable.comp (SHEClosed.Weighted.field_measurable F hv)).sub
      ((Lp.stronglyMeasurable y).measurable.comp measurable_snd)
  have : SFinite (Clock.spaceTime n) := by unfold Clock.spaceTime; infer_instance
  have ht := ((hm.eNorm.pow_const p.toReal).lintegral_prod_right' (ν:=Clock.spaceTime n)).pow_const
    (1/p.toReal)
  refine meas_ae (P:=P) (F:=F) ht ?_
  filter_upwards [he] with ω hω
  rw [Lp.edist_def,eLpNorm_congr_ae (hω.sub (EventuallyEq.rfl (f:=(y:Plane → ℝ))))]
  exact eLpNorm_eq_lintegral_rpow_eNorm_toReal hp hp'
    (hm.comp (f:=fun z => (ω,z)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable

theorem path_meas [F.IsComplete P] (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read (path v) v) : Measurable (path v) := by
  let (n : ℕ) : MeasurableSpace (Lp ℝ 1 (Clock.spaceTime n)) := borel _
  let (n : ℕ) : MeasurableSpace (Lp ℝ 2 (Clock.spaceTime n)) := borel _
  have (n : ℕ) : BorelSpace (Lp ℝ 1 (Clock.spaceTime n)) := ⟨rfl⟩
  have (n : ℕ) : BorelSpace (Lp ℝ 2 (Clock.spaceTime n)) := ⟨rfl⟩
  have : Fact ((1:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have : Fact ((2:ℝ≥0∞) ≠ ∞) := ⟨by simp⟩
  have (n : ℕ) : MeasureTheory.IsSeparable (Clock.spaceTime n) := by unfold Clock.spaceTime; infer_instance
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 1 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have (n : ℕ) : SecondCountableTopology (Lp ℝ 2 (Clock.spaceTime n)) := Lp.SecondCountableTopology
  have hm (n : ℕ) : ∀ᵐ ω ∂P, value (read (path v ω)) =ᵐ[Clock.spaceTime n] value (slices v ω) := by
    filter_upwards [represent_box coords hr hv n] with ω hw
    filter_upwards [hw] with z hz
    exact congrArg NNReal.toReal hz
  have hh : Measurable (fun ω => (path v ω).val) := by
    refine Measurable.of_eval fun n => Measurable.prodMk ?_ ?_
    · exact lp_meas (P:=P) (by norm_num) (by simp) hv
        ((hm n).mono fun ω hw => (first (path v ω) n).trans hw)
    · exact lp_meas (P:=P) (by norm_num) (by simp) hv
        ((hm n).mono fun ω hw => (next (path v ω) n).trans hw)
  have he : Topology.IsInducing (fun e : Space => (e.val : ProductLp)) := ⟨rfl⟩
  apply measurable_of_isOpen
  intro U hU
  obtain ⟨s,hs,rfl⟩ := he.isOpen_iff.mp hU
  exact hh hs.measurableSet

end SHEClosed.Actual.PathSpace
