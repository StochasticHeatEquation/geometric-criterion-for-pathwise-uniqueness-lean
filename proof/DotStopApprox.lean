import DotStopIncrement
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology RealInnerProductSpace
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {Y : Ω → ℝ}

/-- L¹ convergence already supplies a common almost surely convergent
subsequence for the interval under consideration. -/
theorem closed_l1 {Z : ℕ → Ω → ℝ} (h : ∀ j, Increment F P s t (Z j))
    (hi : ∀ j, Integrable (fun ω => Y ω - Z j ω) P)
    (hl : Tendsto (fun j => ∫ ω, |Y ω - Z j ω| ∂P) atTop (𝓝 0)) :
    ClosedIncrement F P s t Y := by
  have hprob : TendstoInMeasure P Z atTop Y := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero ?_
    have hm := (ENNReal.continuous_ofReal.tendsto _).comp hl
    rw [ENNReal.ofReal_zero] at hm
    refine hm.congr' (Eventually.of_forall fun j => ?_)
    have he : Integrable (Z j - Y) P := by
      simpa only [Pi.neg_def,Pi.sub_def,neg_sub] using (hi j).neg
    change ENNReal.ofReal (∫ ω, |Y ω - Z j ω| ∂P) = eLpNorm (Z j - Y) 1 P
    rw [ofReal_integral_eq_lintegral_ofReal (hi j).abs (ae_of_all _ fun _ => abs_nonneg _),
      eLpNorm_one_eq_lintegral_eNorm he.aestronglyMeasurable]
    apply lintegral_congr
    intro ω
    rw [Pi.sub_apply,Real.eNorm_eq_ofReal_abs,abs_sub_comm]
  obtain ⟨k,hk,hw⟩ := hprob.exists_seq_tendsto_ae
  exact ⟨fun j => Z (k j),fun j => h (k j),hw,fun j => hi (k j),hl.comp hk.tendsto_atTop⟩

theorem closed_exact (h : Increment F P s t Y) :
    ClosedIncrement F P s t Y := by
  refine closed_l1 (Z:=fun _ => Y) (fun _ => h) ?_ ?_
  · intro j
    simp
  · simp

/-- Direct L13 specialization. The rank, coefficient, partition and
projection may vary. Both the projection and its error use P. -/
theorem closed_projections {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    (v : ℕ → Ω → E) (h : ℕ → E) (right : ∀ j, Measurable[F t] (v j))
    (hi : ∀ j, MemLp (v j) 2 P)
    (center : ∀ j, ∀ y : Ω → E, Measurable[F s] y → MemLp y 2 P →
      ∫ ω, ⟪y ω,v j ω⟫ ∂P = 0)
    (herr : ∀ j, Integrable (fun ω => Y ω - ⟪h j,v j ω⟫) P)
    (hl : Tendsto (fun j => ∫ ω, |Y ω - ⟪h j,v j ω⟫| ∂P) atTop (𝓝 0)) :
    ClosedIncrement F P s t Y :=
  closed_l1 (Z:=fun j ω => ⟪h j,v j ω⟫)
    (fun j => projected (h j) (right j) (hi j) (center j)) herr hl

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
