import Group12Main.WeakPaths
/- No upper/additive field identity is needed. At points where x < u
   the truncated gap vanishes, so the excess charge is still bounded
   by the upper price. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X U Z : Paths.Process Ω} {μ δ ν : FM}
    {x u v : Paths.Field Ω} {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}

omit m in
theorem gap_price (hj : 0 < γ) (x u : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    (excessField γ u (gap x u) t ω y : ℝ)^γ ≤ (x t ω y : ℝ)^γ := by
  rcases le_total (u t ω y) (x t ω y) with h|h
  · have ht := price_bound hj u (gap x u) t ω y
    rwa [gap, add_tsub_cancel_of_le h] at ht
  · rw [← NNReal.coe_rpow,field_pow hj,gap,tsub_eq_zero_of_le h,add_zero,
      tsub_self, NNReal.coe_zero]
    exact Real.rpow_nonneg (NNReal.coe_nonneg _) _

theorem section_predictable (hp : Paths.PredictableField F.predictable x)
    (t : ℝ≥0) (ω : Ω) : Measurable (x t ω) := by
  have pred : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => x p.1.1 p.1.2 p.2) :=
    Measurable.mono hp (MeasurableSpace.prod_mono
      (predictable_le_ambient F) le_rfl) le_rfl
  exact pred.comp ((measurable_const (a := (t,ω))).prodMk measurable_id)

theorem rep_agree {y : Paths.Field Ω} (hx : Paths.PredictableField F.predictable x)
    (hy : Paths.PredictableField F.predictable y)
    (rx : Paths.RepresentsLeft P X x) (ry : Paths.RepresentsLeft P X y) :
    ∀ᵐ ω ∂P, ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)),
      x t.toNNReal ω =ᵐ[volume] y t.toNNReal ω := by
  filter_upwards [Measure.ae_ae_of_ae_prod rx, Measure.ae_ae_of_ae_prod ry] with ω ex ey
  filter_upwards [ex,ey] with t ax ay
  have axm := section_predictable hx t.toNNReal ω
  have aym := section_predictable hy t.toNNReal ω
  have e : (fun r => (x t.toNNReal ω r : ℝ≥0∞)) =ᵐ[volume]
      (fun r => (y t.toNNReal ω r : ℝ≥0∞)) :=
    (withDensity_eq_iff_of_sigmaFinite (by fun_prop) (by fun_prop)).mp (ax.symm.trans ay)
  exact e.mono fun r hr => ENNReal.coe_injective hr

theorem gap_tilt_transfer {x' u' : Paths.Field Ω}
    (hx : Paths.PredictableField F.predictable x)
    (hu : Paths.PredictableField F.predictable u)
    (rx : Paths.RepresentsLeft P X x) (ru : Paths.RepresentsLeft P U u)
    (hx' : Paths.PredictableField F.predictable x')
    (hu' : Paths.PredictableField F.predictable u')
    (rx' : Paths.RepresentsLeft P X x') (ru' : Paths.RepresentsLeft P U u')
    (he : TiltEquation P F Z (excessField γ u (gap x u)) α γ) :
    TiltEquation P F Z (excessField γ u' (gap x' u')) α γ := by
  intro f r s t st tr A ma
  have trf (b : ℝ≥0) : (∫ ω in A, tilt Z (excessField γ u' (gap x' u')) α γ f r b ω ∂P) =
      ∫ ω in A, tilt Z (excessField γ u (gap x u)) α γ f r b ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (rep_agree hx hx' rx rx'),
      ae_restrict_of_ae (rep_agree hu hu' ru ru')] with ω ex eu
    unfold tilt Resolve.charge
    congr 2
    apply congrArg Neg.neg
    apply integral_congr_ae
    have sub : Ioc (0:ℝ) (b:ℝ) ⊆ Ioi (0:ℝ) := fun _ h => h.1
    filter_upwards [ae_restrict_of_ae_restrict_of_subset sub ex,
      ae_restrict_of_ae_restrict_of_subset sub eu] with l xl ul
    unfold Resolve.price
    apply integral_congr_ae
    filter_upwards [xl,ul] with y xy uy
    simp only [excessField,gap,xy,uy]
  rw [trf,trf,he f r s t st tr A ma]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem gap_data (upper : Evolution p P F (fun _ => μ) X x)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PathData P F p.a δ Z (gap x u))
    (he : TiltEquation P F Z (excessField p.j u (gap x u)) p.a p.j) :
    ExcessTilt.Data p P F (fun _ => δ) Z (excessField p.j u (gap x u)) := by
  have hm := field_pred hu hv.predictable p.j
  refine ⟨⟨⟨gap x u,hv.adapted,hv.initial,hv.cadlag,hv.gaussian,hv.predictable,hv.leftDensity⟩,
    hm⟩,he,?_⟩
  intro f r t ht
  have hw := f.flow_cont.measurable.comp (show Measurable
    (fun z : (ℝ × Ω) × ℝ => (r-(z.1.1.toNNReal : ℝ),z.2)) by fun_prop)
  refine (source_integrable upper f ht).mono_nonneg
    (((hw.pow_const p.a).mul ((price_measurable hm).pow_const p.j)).aestronglyMeasurable)
    (ae_of_all _ fun _ => mul_nonneg (Real.rpow_nonneg ((f.flow _).pos _) _)
      (Real.rpow_nonneg (NNReal.coe_nonneg _) _)) ?_
  filter_upwards with z
  exact mul_le_mul_of_nonneg_left (gap_price (zero_lt_one.trans_le p.hj) x u
    z.1.1.toNNReal z.1.2 z.2) (Real.rpow_nonneg ((f.flow _).pos _) _)

end SHEUnified.Group12.Increment
end
#print axioms SHEUnified.Group12.Increment.gap_price
#print axioms SHEUnified.Group12.Increment.rep_agree
#print axioms SHEUnified.Group12.Increment.gap_tilt_transfer
#print axioms SHEUnified.Group12.Increment.gap_data
