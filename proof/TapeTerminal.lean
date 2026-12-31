import TapeSplit

/- Measurable terminal-state map of the original finite mark scheme.
Its zero fallback never applies to a finite sparse history. -/
open MeasureTheory Set Filter Unified SheTheorem Unified.Absorption
  Unified.Stable SHEClosed.Actual.Driven
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {t d : ℝ} {M N : Tape} {μ ν : FiniteMeasure ℝ}

theorem shotRegular (p : Scheme) (u : Profile) (hs : Sparse M) (t : ℝ) :
    Continuous (SHEClosed.Actual.Limit.shot (M : Measure Point) (strength p u) t) ∧
    Integrable (SHEClosed.Actual.Limit.shot (M : Measure Point) (strength p u) t) := by
  obtain ⟨s,hs⟩ := hs
  rw [show SHEClosed.Actual.Limit.shot (M : Measure Point) (strength p u) t =
    fun x => ∑ z ∈ s, heatKernel (t-z.1) (x-z.2.1) * shotWeight p M u z from
      funext (shotSum p u hs t)]
  constructor
  · apply continuous_finsetSum
    intro z _
    by_cases h : 0 < t-z.1
    · exact ((continuous_heatKernel h).comp (continuous_id.sub continuous_const)).mul continuous_const
    simp [heatKernel,h]
    exact continuous_const
  · apply integrable_finsetSum
    intro z _
    by_cases h : 0 < t-z.1
    · have e (x) : heatKernel (t-z.1) (x-z.2.1) = heatKernel (t-z.1) (z.2.1-x) := by
        rw [show x-z.2.1 = -(z.2.1-x) by ring,heatKernel_neg]
      simp_rw [e]
      exact (integrable_heatKernel_sub h _).mul_const _
    simp [heatKernel,h]

theorem tapeRegular (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d) (hs : Sparse M)
    (ht : 0 < t) : Continuous (field p μ d M t) ∧ Integrable (field p μ d M t) := by
  let v := field p μ d M
  have mv : Measurable (Function.uncurry v) :=
    (field_meas p μ d).comp (f:=fun q => (M,q)) (measurable_const.prodMk measurable_id)
  let b := fun r y => cutoff p.A p.n p.ξ p.γ y (v r y)
  have mb : Measurable (Function.uncurry b) :=
    (measurable_cutoff p.support p.n p.ξ p.γ).comp (f:=fun z : ℝ × ℝ => (z.2,v z.1 z.2))
      (measurable_snd.prodMk mv)
  have lo (x) : ContinuousAt (fun z : ℝ × ℝ => loss b z.1 z.2) (t,x) := by
    refine loss_continuous (n:=p.n) (M:=p.n^p.γ) mb (fun r y => ?_) ht x
    have h := cutoff_bounds p.A p.radius p.shift.le p.power.1 p.power.2 y (v r y)
    exact (abs_of_nonneg h.1).trans_le h.2
  have mc : Continuous (loss b t) := continuous_iff_continuousAt.mpr fun x =>
    (lo x).comp (f:=fun y => (t,y)) (continuous_const.prodMk continuous_id).continuousAt
  have heat : Continuous (HeatStart.evolve μ (t+d)) := continuous_iff_continuousAt.mpr fun x =>
    (HeatStart.joint_continuous μ (add_pos ht hd) x).comp (f:=fun y => (t+d,y))
      (continuous_const.prodMk continuous_id).continuousAt
  obtain ⟨ct,ig⟩ := shotRegular p v hs t
  have e : v t = fun x => forcing p μ d M v t x - p.c*loss b t x :=
    funext fun x => (finite_solution p μ hd hs ht x).2
  constructor
  · change Continuous (v t)
    rw [e]
    exact (heat.add ct).sub (continuous_const.mul mc)
  · refine ((HeatStart.integrable μ (add_pos ht hd)).add ig).mono'
      (mv.comp (measurable_prodMk_left (x:=t))).aestronglyMeasurable ?_
    filter_upwards with x
    have pos := (finite_solution p μ hd hs ht x).1
    rw [Real.norm_of_nonneg pos,(finite_solution p μ hd hs ht x).2]
    refine sub_le_self _ (mul_nonneg p.drift ?_)
    apply setIntegral_nonneg measurableSet_Ioo
    intro r _
    exact integral_nonneg fun y => mul_nonneg (heatKernel_nonneg _ _)
      ((SHEClosed.Joint.evolution p).bounds _ _).1

noncomputable def snapshot (p : Scheme) (μ : FiniteMeasure ℝ) (d t : ℝ) (M : Tape) :
    FiniteMeasure ℝ :=
  let σ := volume.withDensity (fun x => ENNReal.ofReal (field p μ d M t x))
  if h : σ univ < ∞ then ⟨σ,⟨h⟩⟩ else 0

theorem snapshotMeas (p : Scheme) (μ : FiniteMeasure ℝ) (d t : ℝ) :
    Measurable (snapshot p μ d t) := by
  let σ (M : Tape) := (volume : Measure ℝ).withDensity
    (fun x => ENNReal.ofReal (field p μ d M t x))
  have ms : Measurable σ := by
    apply Measure.measurable_of_measurable_coe
    intro U hu
    simp only [σ,withDensity_apply _ hu]
    apply Measurable.lintegral_prod_right
    exact ((field_meas p μ d).comp
      (f:=fun z : Tape × ℝ => (z.1,t,z.2)) (by fun_prop)).ennreal_ofReal
  have hm : MeasurableSet {M | σ M univ < ∞} :=
    measurableSet_lt ((Measure.measurable_coe MeasurableSet.univ).comp ms) measurable_const
  have e (M : Tape) : (snapshot p μ d t M : Measure ℝ) =
      if σ M univ < ∞ then σ M else 0 := by
    by_cases h : σ M univ < ∞
    · unfold snapshot
      erw [dite_eq_left h,ite_eq_left h]
      rfl
    unfold snapshot
    erw [dite_eq_right h,ite_eq_right h]
    rfl
  have hh : Measurable (fun M => (snapshot p μ d t M : Measure ℝ)) := by
    simp_rw [e]
    exact Measurable.ite hm ms measurable_const
  exact hh.subtype_mk

theorem snapshotEq (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d) (hs : Sparse M)
    (ht : 0 < t) : (snapshot p μ d t M : Measure ℝ) =
    volume.withDensity (fun x => ENNReal.ofReal (field p μ d M t x)) := by
  have i := (tapeRegular p μ hd hs ht).2
  have h : (volume.withDensity (fun x => ENNReal.ofReal (field p μ d M t x))) univ < ∞ := by
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal i (ae_of_all _ fun x => (finite_solution p μ hd hs ht x).1)]
    exact ENNReal.ofReal_lt_top
  unfold snapshot
  erw [dite_eq_left h]
  rfl

theorem snapshotRegular (p : Scheme) (μ : FiniteMeasure ℝ) (hd : 0 < d) (hs : Sparse M)
    (ht : 0 < t) : snapshot p μ d t M ∈ Shift.regularMeasures := by
  refine ⟨fun x => (field p μ d M t x).toNNReal,
    (show Continuous Real.toNNReal by fun_prop).comp (tapeRegular p μ hd hs ht).1,?_⟩
  rw [snapshotEq p μ hd hs ht]
  rfl

theorem snapshotOrder (p : Scheme) (hm : (μ : Measure ℝ) ≤ ν) (hd : 0 < d)
    (em : (M : Measure Point) ≤ N) (hn : Sparse N) (ht : 0 < t) :
    (snapshot p μ d t M : Measure ℝ) ≤ snapshot p ν d t N := by
  have hM : Sparse M := by
    obtain ⟨s,h⟩ := hn
    exact ⟨s,ae_mono em h⟩
  rw [snapshotEq p μ hd hM ht,snapshotEq p ν hd hn ht]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (fieldOrder p hm hd em hn ht x))

end CriticalGeometry
