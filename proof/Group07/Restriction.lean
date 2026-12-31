import Group07.Basis
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Measure.Prod

open Filter Set MeasureTheory
open scoped Topology ENNReal
noncomputable section
namespace Unified.Group07

variable {α : Type*} [MeasurableSpace α] {μ ν : Measure α}

def restrictLinear (h : ν ≤ μ) : Lp ℝ 2 μ →ₗ[ℝ] Lp ℝ 2 ν where
  toFun f := ((Lp.memLp f).mono_measure h).toLp f
  map_add' f g := by
    exact MemLp.toLp_congr _ ((Lp.memLp f).mono_measure h |>.add
      ((Lp.memLp g).mono_measure h)) (ae_mono h (Lp.coeFn_add f g))
  map_smul' c f := by
    exact MemLp.toLp_congr _ (((Lp.memLp f).mono_measure h).const_smul c)
      (ae_mono h (Lp.coeFn_smul c f))

theorem restrictLinear_contract (h : ν ≤ μ) (f : Lp ℝ 2 μ) :
    ‖restrictLinear h f‖ ≤ ‖f‖ := by
  change ‖((Lp.memLp f).mono_measure h).toLp f‖ ≤ ‖f‖
  rw [Lp.norm_toLp,Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_mono_measure _ h)

def restrictL2 (h : ν ≤ μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 ν :=
  (restrictLinear h).mkContinuous 1 (fun f => by simpa using restrictLinear_contract h f)

theorem restrictL2_ae (h : ν ≤ μ) (f : Lp ℝ 2 μ) :
    (restrictL2 h f : α → ℝ) =ᵐ[ν] f :=
  MemLp.coeFn_toLp ((Lp.memLp f).mono_measure h)

def extendL2 {s : Set α} (hs : MeasurableSet s) : Lp ℝ 2 (μ.restrict s) →ₗᵢ[ℝ] Lp ℝ 2 μ where
  toFun f := ((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
    (Lp.memLp f)).toLp (s.indicator f)
  map_add' f g := by
    have ha := (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)
    have hb := (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp g)
    refine MemLp.toLp_congr _ (ha.add hb) ?_
    filter_upwards [ae_restrict_iff' hs |>.mp (Lp.coeFn_add f g)] with x hx
    by_cases h : x ∈ s
    · simp only [Pi.add_apply, indicator_of_mem h]
      exact hx h
    · simp [h]
  map_smul' c f := by
    have ha := (memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr (Lp.memLp f)
    refine MemLp.toLp_congr _ (ha.const_smul c) ?_
    filter_upwards [ae_restrict_iff' hs |>.mp (Lp.coeFn_smul c f)] with x hx
    by_cases h : x ∈ s
    · simp [h,hx h]
    · simp [h]
  norm_map' f := by
    change ‖((memLp_indicator_iff_restrict hs.nullMeasurableSet).mpr
      (Lp.memLp f)).toLp (s.indicator f)‖ = ‖f‖
    rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet]

theorem exists_extension {s : Set α} (hs : MeasurableSet s) (he : ν = μ.restrict s) :
    Nonempty (Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ) := by
  subst ν
  exact ⟨extendL2 hs⟩

theorem liftedTail (h : ν ≤ μ) (J : Lp ℝ 2 ν →ₗᵢ[ℝ] Lp ℝ 2 μ)
    (e : HilbertBasis ℕ ℝ (Lp ℝ 2 ν)) :
    ∃ A : ℕ → Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ, (∀ m x, ‖A m x‖ ≤ ‖x‖) ∧
      (∀ x, Tendsto (fun m => A m x) atTop (𝓝 0)) ∧
      ∀ m x, ‖A m x‖ₑ = ‖basisTail e m (restrictL2 h x)‖ₑ := by
  refine ⟨fun m => J.toContinuousLinearMap.comp ((basisTail e m).comp (restrictL2 h)), ?_, ?_, ?_⟩
  · intro m x
    change ‖J (basisTail e m (restrictL2 h x))‖ ≤ ‖x‖
    rw [J.norm_map]
    exact (basisTail_contract e m _).trans (restrictLinear_contract h x)
  · intro x
    have t := (J.continuous.tendsto 0).comp (basisTail_strong e (restrictL2 h x))
    rw [map_zero] at t
    exact t
  · intro m x
    change ‖J (basisTail e m (restrictL2 h x))‖ₑ = _
    rw [← ofReal_norm,← ofReal_norm,J.norm_map]

end Unified.Group07

#check Unified.Group07.restrictLinear_contract
#print axioms Unified.Group07.restrictLinear_contract
#check Unified.Group07.restrictL2_ae
#print axioms Unified.Group07.restrictL2_ae
#check Unified.Group07.extendL2
#print axioms Unified.Group07.extendL2
#check Unified.Group07.exists_extension
#print axioms Unified.Group07.exists_extension
#check Unified.Group07.liftedTail
#print axioms Unified.Group07.liftedTail
