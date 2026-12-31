import Unified.Local17.JumpDriver

/-! From g20 44989ba16 WindowIntegral, for the common dilation filtration. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom.Jump
open Unified.Stable Filter Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


variable {a : Index} {x : ℝ} {g : Ω × Point → ℝ} {h : ℝ≥0}

theorem inverse_pred (F : Filtration ℝ≥0 m) (hh : 0 < h) :
    Measurable[F.predictable,(changed F hh).predictable]
      (fun p : ℝ≥0 × Ω => (p.1/h,p.2)) := by
  rw [measurable_iff_le_map]
  apply measurableSpace_le_predictable_of_measurableSet
  · intro A hA
    change MeasurableSet[F.predictable]
      ((fun p : ℝ≥0 × Ω => (p.1/h,p.2)) ⁻¹' ({0} ×ˢ A))
    have he : (fun p : ℝ≥0 × Ω => (p.1/h,p.2)) ⁻¹' ({0} ×ˢ A) = {0} ×ˢ A := by
      ext z
      simp [div_eq_zero_iff,hh.ne']
    rw [he]
    apply measurableSet_predictable_singleton_bot_prod
    change MeasurableSet[F (h*0)] A at hA
    rwa [mul_zero] at hA
  intro b A hA
  change MeasurableSet[F.predictable]
    ((fun p : ℝ≥0 × Ω => (p.1/h,p.2)) ⁻¹' (Ioi b ×ˢ A))
  have he : (fun p : ℝ≥0 × Ω => (p.1/h,p.2)) ⁻¹' (Ioi b ×ˢ A) = Ioi (h*b) ×ˢ A := by
    ext z
    simp only [mem_preimage,mem_prod,mem_Ioi,lt_div_iff₀ hh,mul_comm h]
  rw [he]
  exact measurableSet_predictable_Ioi_prod hA

def back (a : Index) (h : ℝ≥0) (x : ℝ) (g : Ω × Point → ℝ) (z : Ω × Point) :=
  g (z.1,rescale a h x z.2)

theorem back_pred (hh : 0 < h) (a : Index) (x : ℝ) (p : MarkedPredictable (changed F hh) g) :
    MarkedPredictable F (back a h x g) := by
  have f : Measurable (Prod.map (fun y : ℝ => (y-x)/Real.sqrt h)
      (fun z : ℝ => z/markUnit a h)) := by fun_prop
  unfold MarkedPredictable at p
  have hp := Measurable.comp p ((inverse_pred F hh).prodMap f)
  exact hp

theorem back_approx (hh : 0 < h) (x : ℝ) {f : ℕ → Ω × Point → ℝ}
    (p : Approx a (changed F hh) g f) :
    Approx a F (back a h x g) (fun n => back a h x (f n)) := by
  refine ⟨fun n => ?_,fun n z => p.dom n _,fun z => p.lim _⟩
  obtain ⟨B,hB⟩ := (p.finite n).bounded
  obtain ⟨A,hA⟩ := (p.finite n).support
  exact ⟨back_pred hh a x (p.finite n).pred,⟨B,fun z => hB _⟩,
    ⟨pull hh x A,fun z hz => hA (z.1,rescale a h x z.2) hz⟩⟩

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem value_scale (D : MarkedPRM a P F) (hh : 0 < h) (x : ℝ)
    (p : MarkedPredictable (changed F hh) g) (t : ℝ≥0) (ω : Ω) :
    D.value (back a h x g) t ω = (scaledPRM D hh x).value g (t/h) ω := by
  have he (N : Measure Point) :
      (∫ q in {q : Point | q.1 ≤ t/h}, g (ω,q) ∂N.map (rescale a h x)) =
        ∫ q in {q : Point | q.1 ≤ t}, back a h x g (ω,q) ∂N := by
    have hs : rescale a h x ⁻¹' {q : Point | q.1 ≤ t/h} = {q : Point | q.1 ≤ t} := by
      ext q
      exact div_le_div_iff_of_pos_right hh
    rw [Measure.restrict_map (rescale_meas _ _ _) (measurableSet_le measurable_fst measurable_const),
      hs,integral_map (rescale_meas _ _ _).aemeasurable
        (show Measurable (fun q : Point => g (ω,q)) from
          p.measurable.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable]
    rfl
  have hm := he (intensity a)
  rw [intensity_map a hh] at hm
  exact (congrArg₂ (· - ·) (he (D.N ω)) hm).symm

theorem compensated_scale [F.IsComplete P] (hh : 0 < h) {I J : ℝ≥0 → Ω → ℝ}
    (hi : Compensated D (back a h x g) I)
    (hj : Compensated (scaledPRM D hh x) g J) :
    ∀ᵐ ω ∂P, ∀ t, I t ω = J (t/h) ω := by
  have hc := canonical hj.predictable a
  refine hi.isIntegral.unique ((D.approx_iff hi.localCost hi.predictable
    (back_approx hh x hc) (fun t => J (t/h))).mp ?_)
  intro T ε hε
  have ht := ((scaledPRM D hh x).canonical_iff g J).mpr hj.isIntegral (T/h) ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le)
    (fun n => measure_mono ?_)
  rintro ω ⟨t,ht',hw⟩
  exact ⟨t/h,div_le_div_of_nonneg_right ht' hh.le,by
    rwa [← value_scale D hh x (hc.finite n).pred t ω]⟩

end Unified.Local17.Zoom.Jump

#check Unified.Local17.Zoom.Jump.inverse_pred
#print axioms Unified.Local17.Zoom.Jump.inverse_pred
#check Unified.Local17.Zoom.Jump.back
#print axioms Unified.Local17.Zoom.Jump.back
#check Unified.Local17.Zoom.Jump.back_pred
#print axioms Unified.Local17.Zoom.Jump.back_pred
#check Unified.Local17.Zoom.Jump.back_approx
#print axioms Unified.Local17.Zoom.Jump.back_approx
#check Unified.Local17.Zoom.Jump.value_scale
#print axioms Unified.Local17.Zoom.Jump.value_scale
#check Unified.Local17.Zoom.Jump.compensated_scale
#print axioms Unified.Local17.Zoom.Jump.compensated_scale
