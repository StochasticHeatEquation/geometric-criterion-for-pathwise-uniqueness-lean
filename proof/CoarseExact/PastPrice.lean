import CoarseExact.JointValue
import Unified.Local18.DriftAdapted

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- On each fixed past sigma field, the true signed price admits a jointly
measurable clipped version agreeing on its entire preceding time strip. -/
theorem price_past_joint (hp : Paths.PredictableField F.predictable a)
    (T : ℝ≥0) (n : ℕ) (s : ℝ) :
    ∃ f : ℝ → Ω → ℝ, @Measurable (ℝ × Ω) ℝ
      ((inferInstance : MeasurableSpace ℝ).prod (F (clock ((T:ℝ)+δ) s)))
      inferInstance (Function.uncurry f) ∧
      ∀ v ≥ s, f v = price r γ K e R δ T a n v := by
  let b := (T:ℝ)+δ
  let t := clock b s
  let c (v : ℝ) : Iic t := ⟨min (clock b v) t,min_le_right (clock b v) t⟩
  let τ := fun ω => min (cut a T n ω) t
  let f := readPrice r γ K e R (fun v => (c v).val) a τ
  have he (v : ℝ) (hv : s ≤ v) : price r γ K e R δ T a n v = f v := by
    have hv' : clock b v ≤ t := Real.toNNReal_mono (sub_le_sub_left hv b)
    funext ω
    change readPrice r γ K e R (clock b) a (cut a T n) v ω = _
    simp only [f,readPrice,c,τ,min_eq_left hv',le_min_iff,hv',and_true]
  have hτ : Measurable[F t] τ := min_read (cut_stop hp T n) t
  let : MeasurableSpace Ω := F t
  have hc : Measurable c :=
    ((show Measurable (clock b) by unfold clock; fun_prop).min measurable_const).subtype_mk
  have ht : @Measurable ((ℝ × Ω) × ℝ) (ℝ≥0 × Ω) _ F.predictable
      (fun p => ((c p.1.1).val,p.1.2)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := t)).comp
      ((hc.comp measurable_fst.fst).prodMk measurable_fst.snd)
  have hm : Measurable (Function.uncurry f) :=
    price_meas (measurable_subtypeVal.comp hc) hτ
      (NNReal.continuous_coe.measurable.comp (hp.comp (ht.prodMk measurable_snd)))
  exact ⟨f,hm,fun v hv => (he v hv).symm⟩

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.price_past_joint
