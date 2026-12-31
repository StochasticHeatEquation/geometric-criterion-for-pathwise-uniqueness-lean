import G19Coalesced
import G19MarkBudget
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {a : Stable.Index} {r s : Scalar Ω} {P : Measure Ω} [IsProbabilityMeasure P]

variable {D B A : MarkedPRM a P F}

def scaledSum (D B : MarkedPRM a P F) (r s : Scalar Ω) (w : Ω) :=
  coalesced r s w (D.N w) (B.N w)

theorem scaled_value (un : UnitWeights F a.val r s) (he : A.N =ᵐ[P] scaledSum D B r s)
    {g : Ω × Point → ℝ} (h : SimpleWindow a F g) (gz : ∀ w t x, g (w,t,x,0) = 0) :
    ∀ᵐ w ∂P, ∀ t, A.value g t w =
      D.value (shrinkMark r g) t w + B.value (shrinkMark s g) t w := by
  obtain ⟨C,hC⟩ := h.bounded
  obtain ⟨S,hS⟩ := h.support
  filter_upwards [he,A.version S] with w hw hn t
  have mg : Measurable (fun q => g (w,q)) := h.pred.measurable.comp measurable_prodMk_left
  have m := coalesced_intensity un w
  have nf : A.N w S.carrier ≠ ∞ := by rw [hn]; exact ENNReal.natCast_ne_top _
  have h₁ := MarkedPRM.finite_section S h.pred hC hS w nf
  have h₂ := MarkedPRM.finite_section S h.pred hC hS w S.finite
  change A.N w = coalesced r s w (D.N w) (B.N w) at hw
  rw [hw] at h₁
  have i := cut_coalesced un.1 un.2.1 w (D.N w) (B.N w) mg (gz w)
    h₁ t
  have j := cut_coalesced un.1 un.2.1 w (intensity a) (intensity a) mg (gz w)
    (by rw [m]; exact h₂) t
  rw [m] at j
  unfold MarkedPRM.value Stable.raw
  rw [hw,i,j,add_sub_add_comm]
  rfl

theorem rescale_compensated [F.IsComplete P] [F.IsRightContinuous]
    (un : UnitWeights F a.val r s) (he : A.N =ᵐ[P] scaledSum D B r s) :
    MarkedRescaling D B A r s := by
  intro g pg gz I K hi hk
  have hc := mix_cost un pg gz hi.localCost hk.localCost
  have hi' := (D.approx_iff hi.localCost hi.predictable
    (shrink_approx pg gz a un.1 (fun t w x => (unit_le un t w x).1)) I).mpr hi.isIntegral
  have hk' := (B.approx_iff hk.localCost hk.predictable
    (shrink_approx pg gz a un.2.1 (fun t w x => (unit_le un t w x).2)) K).mpr hk.isIntegral
  have ag := approx_grow pg a
  refine (compensated_iff pg).mpr ⟨hc,(A.approx_iff hc pg ag (I+K)).mp ?_⟩
  intro T ε hε
  have ht := (hi' T _ (half_pos hε)).add (hk' T _ (half_pos hε))
  rw [add_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => bot_le) ?_
  intro n
  refine (measure_mono_ae ?_).trans (measure_union_le _ _)
  filter_upwards [scaled_value un he (ag.finite n) (grow_zero gz a n)] with w hw
  rintro ⟨t,ht',h⟩
  simp only [hw,Pi.add_apply,add_sub_add_comm] at h
  by_cases hu : ε/2 < |D.value (shrinkMark r (growClip a g n)) t w - I t w|
  · exact Or.inl ⟨t,ht',hu⟩
  refine Or.inr ⟨t,ht',?_⟩
  have hb := h.trans_le (abs_add_le _ _)
  linarith

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.scaledSum
#print axioms SHEUnified.Group19.Triangle.scaledSum
#check @SHEUnified.Group19.Triangle.scaled_value
#print axioms SHEUnified.Group19.Triangle.scaled_value
#check @SHEUnified.Group19.Triangle.rescale_compensated
#print axioms SHEUnified.Group19.Triangle.rescale_compensated

