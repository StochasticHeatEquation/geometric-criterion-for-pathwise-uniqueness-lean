import Actual.HilbertTight
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace
abbrev B (T : ℕ) := Lp ℝ 1 (Clock.spaceTime T)

theorem window_fin (T : ℕ) (r : ℝ) : Clock.spaceTime T (outside r)ᶜ ≠ ∞ := by
  have he : (outside r)ᶜ = (univ : Set ℝ) ×ˢ Icc (-r) r := by
    ext z
    simp [Conditional.outside,abs_le]
  rw [he,Clock.spaceTime,Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Icc,Real.volume_Ioc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

def cut (T : ℕ) (r : ℝ) : H T →L[ℝ] B T :=
  (ContinuousLinearMap.mul ℝ ℝ).holderL (Clock.spaceTime T) 2 2 1
    (indicatorConstLp 2 (measurable_outside r).compl (window_fin T r) (1:ℝ))

theorem cut_ae (r : ℝ) (x : H T) :
    (cut T r x : Plane → ℝ) =ᵐ[Clock.spaceTime T] (outside r)ᶜ.indicator (x : Plane → ℝ) := by
  let y : H T := indicatorConstLp 2 (measurable_outside r).compl (window_fin T r) (1:ℝ)
  have hy : (y : Plane → ℝ) =ᵐ[Clock.spaceTime T] (outside r)ᶜ.indicator (fun _ => 1) :=
    indicatorConstLp_coeFn
  refine ((ContinuousLinearMap.mul ℝ ℝ).coeFn_holder (r:=1) y x).trans ?_
  filter_upwards [hy] with z hz
  change y z * x z = _
  rw [hz]
  by_cases h : z ∈ (outside r)ᶜ <;> simp only [indicator,h,ite_true,ite_false,one_mul,zero_mul]

def Y (T : ℕ) (v : Paths.Field Ω) (ω : Ω) : B T := ((path v ω).val T).1

theorem cut_error (T : ℕ) (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read (path v) v) (r : ℝ) :
    ∀ᵐ ω ∂P, ‖Y T v ω - cut T r (X T v ω)‖ₑ =
      mass ((Clock.spaceTime T).restrict (outside r)) (V v) ω := by
  filter_upwards [represent_box coords hr hv T] with ω hw
  rw [Lp.eNorm_def,eLpNorm_one_eq_lintegral_eNorm (Lp.stronglyMeasurable _).aestronglyMeasurable,
    mass,← lintegral_indicator (measurable_outside r)]
  apply lintegral_congr_ae
  filter_upwards [Lp.coeFn_sub (Y T v ω) (cut T r (X T v ω)),cut_ae r (X T v ω),
    first (path v ω) T,PathSpace.next (path v ω) T,hw] with z hs hc h1 h2 hz
  change Y T v ω z = _ at h1
  change X T v ω z = _ at h2
  rw [hs,Pi.sub_apply,hc,h1]
  by_cases h : z ∈ outside r
  · rw [indicator_of_notMem (notMem_compl_iff.mpr h),sub_zero,indicator_of_mem h,
      Real.eNorm_of_nonneg (show 0 ≤ value (read (path v ω)) z from NNReal.coe_nonneg _)]
    exact congrArg ENNReal.ofReal (congrArg NNReal.toReal hz)
  · rw [indicator_of_mem (mem_compl h),h2,sub_self,eNorm_zero,indicator_of_notMem h]

open Driven PathSpace
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] [∀ n, (Fn n).IsRightContinuous]
    {j : ℕ → ℕ} {C : ℝ≥0∞}
    (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (μ : FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (h : Admissible a γ)
local notation "Vn" => (fun n => stage (D n) (L n) μ b (hp n) h.range)

theorem tight_B (hT : 0 < T) (hj : ∀ n, 2 ≤ j n)
    (hc : C ≠ ∞) (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    TightRV Pn (fun n => Y T (Vn n)) := by
  apply tight_approx
  intro d hd ε hε
  have hd' := ENNReal.ofReal_pos.mpr hd
  obtain ⟨r,hr⟩ := (ENNReal.tendsto_nhds_zero.mp (tail_zero μ hT) _
    (ENNReal.mul_pos hε.ne' hd'.ne')).exists
  refine ⟨_,(tight_H D L μ b hp h hT hj hc hs).image (cut T r).continuous,fun n => ?_⟩
  have hv := stage_pred (D n) (L n) μ b (hp n) h.range
  have hm : Measurable (mass ((Clock.spaceTime T).restrict (outside r)) (V (Vn n))) :=
    (V_meas hv).lintegral_prod_right
  have ht := tail_mass_le (D n) (L n) μ b (hp n) h T (hj n) r
  refine le_trans (measure_mono_ae ?_) ((meas_ge_le_lintegral_div hm.aemeasurable hd'.ne'
    ENNReal.ofReal_ne_top).trans ((ENNReal.div_le_iff hd'.ne' ENNReal.ofReal_ne_top).mpr (ht.trans hr)))
  filter_upwards [cut_error T hv (stage_rep (D n) (L n) μ b (hp n) h.range) r] with ω hw
  intro he
  change ENNReal.ofReal d ≤ mass ((Clock.spaceTime T).restrict (outside r)) (V (Vn n)) ω
  rw [← hw,← ofReal_norm,← dist_eq_norm]
  exact ENNReal.ofReal_le_ofReal (le_of_lt he)

theorem tight_strip (T : ℕ) (hj : ∀ n, 2 ≤ j n)
    (hc : C ≠ ∞) (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    TightRV Pn (fun n ω => (path (Vn n) ω).val T) := by
  rcases Nat.eq_zero_or_pos T with rfl|hT
  · intro ε hε
    refine ⟨{0},isCompact_singleton,fun n => ?_⟩
    have he (ω : Ωn n) : (path (Vn n) ω).val 0 = 0 := by
      apply Prod.ext <;> apply Lp.ext <;> simp [Clock.spaceTime,Filter.EventuallyEq]
    simp [he]
  exact (tight_B D L μ b hp h hT hj hc hs).pair (tight_H D L μ b hp h hT hj hc hs)

theorem tight_E (hj : ∀ n, 2 ≤ j n) (hc : C ≠ ∞)
    (hs : ∀ n, ScaleBound δ (weight (L n)) a C) :
    TightRV Pn (fun n => path (Vn n)) := by
  have ht : TightRV Pn (fun n ω => ((path (Vn n) ω).val : ProductLp)) :=
    tight_countable (fun i => tight_strip D L μ b hp h i hj hc hs)
  intro ε hε
  obtain ⟨K,hK,hm⟩ := ht ε hε
  have hi : IsCompact ((fun e : Space => e.val) ⁻¹' K) :=
    consistent_closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK
  exact ⟨_,hi,hm⟩

end SHEClosed.Actual.Tight
