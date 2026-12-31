import R11GatePair
import Unified.Theory15.MildAfterCutSpace

/-! L09 supplies common-Walsh subtraction. Here the forcing hypotheses
are verified from predictability and the upper field's pathwise square
norm alone. In particular neither order nor a second moment is assumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16.Strong (Fixed amplitude_lip)
open SHEClosed.Actual (amplitude amplitude_pred)
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv
namespace DotCM.Order43
set_option maxHeartbeats 2400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous]
    {γ : ℝ} {u v : Paths.Field Ω} {T : ℝ≥0} {M N : ℝ≥0 → Ω → Conv.Space}

def castField (v : Paths.Field Ω) (t : ℝ≥0) (ω : Ω) (x : ℝ) := (v t ω x : ℝ)

omit [IsProbabilityMeasure P] [G.IsComplete P] [G.IsRightContinuous] in
theorem cast_pred (hv : Paths.PredictableField G.predictable v) :
    PredictableField G (castField v) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := G.predictable
  exact NNReal.continuous_coe.measurable.comp hv

omit [IsProbabilityMeasure P] [G.IsComplete P] [G.IsRightContinuous] in
theorem amplitude_square (a : Fixed 2) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (hv : Paths.PredictableField G.predictable v) {ω : Ω}
    (h : MemLp (slice (castField v) ω) 2 (Clock.spaceTime T)) :
    MemLp (slice (castField (amplitude a.scheme γ v)) ω) 2 (Clock.spaceTime T) := by
  have p : Tail.Pred G (castField (amplitude a.scheme γ v)) :=
    cast_pred (amplitude_pred a.scheme γ hv)
  have b : MemLp (fun x => a.lip γ * slice (castField v) ω x) 2 (Clock.spaceTime T) :=
    by apply MemLp.const_mul; exact h
  apply b.of_le (slice_meas p ω).aestronglyMeasurable
  filter_upwards with x
  have e := amplitude_lip (u := v) (v := (0 : Paths.Field Ω)) a hg hl x.1.toNNReal ω x.2
  have hz : amplitude a.scheme γ (0 : Paths.Field Ω) x.1.toNNReal ω x.2 = 0 := by
    simp [Fixed.scheme,amplitude]
  simp only [hz,Pi.zero_apply,NNReal.coe_zero,sub_zero] at e
  have hn : 0 ≤ a.lip γ := mul_nonneg hg (Real.rpow_nonneg a.pos.le _)
  simpa only [slice,castField,Real.norm_eq_abs,abs_mul,abs_of_nonneg hn] using e

def onBox (Q : NoiseSet) (C : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :=
  Q.carrier.indicator (fun q => C * slice H ω q)

omit [IsProbabilityMeasure P] [G.IsComplete P] [G.IsRightContinuous] in
theorem box_scalar {H : ℝ≥0 → Ω → ℝ → ℝ} (Q : NoiseSet) (C : ℝ) (pred : PredictableField G H)
    (sq : ∀ᵐ ω ∂P, MemLp (slice H ω) 2 (Clock.spaceTime T)) :
    ScalarData P G T none (onBox Q C H) := by
  have mh : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) :=
    Measurable.mono pred (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  have mp : Measurable (fun z : Ω × (ℝ × ℝ) => slice H z.1 z.2) :=
    mh.comp (((measurable_real_toNNReal.comp measurable_snd.fst).prodMk
      measurable_fst).prodMk measurable_snd.snd)
  have h2 : ∀ᵐ z ∂P, MemLp (fun p => C * slice H z p) 2 (Clock.spaceTime T) :=
    sq.mono fun _ h => by apply MemLp.const_mul; exact h
  refine ⟨?_,?_,?_,?_,?_⟩
  · have e : Function.uncurry (onBox Q C H) =
        (Prod.snd ⁻¹' Q.carrier).indicator (fun z : Ω × (ℝ × ℝ) => C * slice H z.1 z.2) := by
      funext z
      by_cases h : z.2 ∈ Q.carrier <;> simp [Function.uncurry,onBox,h]
    rw [e]
    exact (measurable_const.mul mp).indicator (measurable_snd Q.measurable)
  · intro r _ z
    by_cases hm : (r,z) ∈ Q.carrier
    · simp only [onBox,indicator_of_mem hm,slice]
      exact measurable_const.mul ((pred.measurable_section r.toNNReal).comp
        (measurable_id.prodMk measurable_const))
    simp only [onBox,indicator_of_notMem hm]
    exact measurable_const
  · exact ae_of_all _ fun _ => ae_of_all _ fun p hp => (hp (mem_univ _)).elim
  · have hf : Clock.spaceTime T Q.carrier ≠ ∞ := by
      rw [Clock.spaceTime,Measure.restrict_prod_eq_prod_univ,← Measure.volume_eq_prod]
      exact ne_top_of_le_ne_top Q.finiteVolume (Measure.restrict_le_self _)
    filter_upwards [h2] with z hz
    letI : IsFiniteMeasure ((Clock.spaceTime T).restrict Q.carrier) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact lt_top_iff_ne_top.mpr hf⟩
    exact (integrable_indicator_iff Q.measurable).mpr ((hz.restrict _).integrable (by norm_num))
  exact h2.mono fun _ hz => hz.indicator Q.measurable.nullMeasurableSet

omit [IsProbabilityMeasure P] [G.IsComplete P] [G.IsRightContinuous] in
theorem white_scalar (a : Fixed 2) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (hv : Paths.PredictableField G.predictable v)
    (sq : ∀ᵐ ω ∂P, MemLp (slice (castField v) ω) 2 (Theory15.AfterCut.slab 0 1)) :
    ScalarData P G 1 none (DS5.L08Gate.forcing a.ξ γ v) := by
  let C := Real.sqrt 2 / Real.sqrt (DS5.Box.area.real univ)
  have e : DS5.L08Gate.forcing a.ξ γ v =
      DS5.L08Gate.cutField C (castField (amplitude a.scheme γ v)) := by
    funext z p
    by_cases h : p ∈ rect.carrier
    · have hp := (DS5.Moments.amp_bounds a.pos.le hg hl (v p.1.toNNReal z p.2).coe_nonneg).1
      rw [DS5.L08Gate.forcing,DS5.L08Gate.cutField,indicator_of_mem h,indicator_of_mem h,
        DS5.Mass.density,DS5.Gauss.b,DS5.Box.fld,max_eq_left (mul_nonneg (by positivity) hp)]
      unfold DS5.Moments.amp at hp ⊢
      rw [max_eq_left (NNReal.coe_nonneg _)] at hp ⊢
      simp only [slice,castField,Fixed.scheme,amplitude,a.full rfl,mem_univ,ite_true,
        Real.coe_toNNReal _ hp, C]
    simp [DS5.L08Gate.forcing,DS5.L08Gate.cutField,h]
  rw [e]
  change ScalarData P G 1 none (onBox rect C (castField (amplitude a.scheme γ v)))
  apply box_scalar rect C (cast_pred (amplitude_pred a.scheme γ hv))
  have he : Theory15.AfterCut.slab 0 1 = Clock.spaceTime 1 := by
    rw [Theory15.AfterCut.slab_eq,Clock.spaceTime,NNReal.coe_zero]
  rw [he] at sq
  exact sq.mono fun _ h => amplitude_square a hg hl hv h

theorem white_positive (W : WhiteNoise P G) (a : Fixed 2) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u) (hv : Paths.PredictableField G.predictable v)
    {ρ : Ω → ℝ × ℝ → ℝ} (src : ScalarData P G T none ρ)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    (h : Group16Stop.Mild P G T (spatialDomain none) (stableHeat none)
       (fun _ => 0) (asSource T ρ (DS5.L08Gate.zeroAtoms G)) 0 (DS5.L08Gate.diff u v)
       (Group16Stop.white W (stableHeat none) T (DS5.L08Gate.coeff a γ u v)
         (DS5.L08Gate.diff u v))) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2 := by
  have hd : ValidDomain none := by intro I e; cases e
  have hμ : ∀ᵐ _ω ∂P, ∀ᵐ y ∂(0 : FiniteMeasure ℝ).toMeasure, y ∈ spatialDomain none :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => mem_univ _
  have ht : ∀ᵐ ω ∂P, proper T none (DS5.L08Gate.zeroAtoms G) ω :=
    ae_of_all _ fun _ i => Fin.elim0 i
  have hq := (gaussian_linear_positive W hd (DS5.L08Gate.coeff_multiplier a hg hl hu hv)
    src ho (μ := fun _ => 0) measurable_const hμ ht h).1
  filter_upwards [hq] with ω hω
  filter_upwards [hω] with p hp
  change 0 ≤ (spatialDomain none).indicator (DS5.L08Gate.diff u v p.1.toNNReal ω) p.2 at hp
  rw [indicator_of_mem (show p.2 ∈ spatialDomain none from mem_univ _)] at hp
  exact NNReal.coe_le_coe.mp (sub_nonneg.mp hp)

theorem white_raw (W : WhiteNoise P G) (a : Fixed 2) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u) (hv : Paths.PredictableField G.predictable v)
    (sq : ∀ᵐ ω ∂P, MemLp (slice (castField v) ω) 2 (Theory15.AfterCut.slab 0 1))
    (eq : DS5.L08Gate.RawWhite W a γ u v) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime 1, u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2 := by
  have src := white_scalar a hg hl hv sq
  have hp : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime 1, 0 ≤ DS5.L08Gate.forcing a.ξ γ v ω p :=
    ae_of_all _ fun _ => ae_of_all _ fun _ => indicator_nonneg (fun _ _ => le_max_right _ _) _
  exact white_positive W a hg hl hu hv src hp (DS5.L08Gate.raw_mild W a hg hl hu hv src eq)

end DotCM.Order43
