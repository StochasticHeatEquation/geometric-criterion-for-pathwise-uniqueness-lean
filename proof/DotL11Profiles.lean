import DotL11ExactInput

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt

abbrev Shape := ℝ → ℝ → ℝ

/-- The second derivatives need only converge spatially almost everywhere.
The endpoint convergence is against an arbitrary finite measure, including atoms. -/
structure Profiles (K e R δ : ℝ) (T : ℝ≥0) (f q : ℕ → Shape) (C : ℝ) : Prop where
  meas : ∀ j, Measurable (Function.uncurry (f j))
  heatMeas : ∀ j, Measurable (Function.uncurry (q j))
  bound : ∀ j v, v ∈ Icc δ ((T:ℝ)+δ) → ∀ y, ‖f j v y‖ ≤ C
  heatBound : ∀ j v, v ∈ Icc δ ((T:ℝ)+δ) → ∀ y, ‖q j v y‖ ≤ C
  limit : ∀ v ∈ Icc δ ((T:ℝ)+δ), ∀ y, Tendsto (fun j => f j v y) atTop (𝓝 (V K e R v y))
  heatLimit : ∀ v ∈ Icc δ ((T:ℝ)+δ),
    ∀ᵐ y ∂(volume : Measure ℝ), Tendsto (fun j => q j v y) atTop (𝓝 (heat K e R v y))

variable {f q : ℕ → Shape} {C s : ℝ}

theorem Profiles.endpoint (h : Profiles K e R δ T f q C)
    (μ : Unified.Laplace30.State) (hs : s ∈ Icc δ ((T:ℝ)+δ)) :
    Tendsto (fun j => obs (f j s) μ) atTop (𝓝 (obs (V K e R s) μ)) := by
  refine tendsto_integral_of_dominated_convergence (μ:=μ.toMeasure) (fun _ => C)
    (fun j => ?_) (integrable_const C) (fun j => ae_of_all _ (h.bound j s hs))
    (ae_of_all _ (h.limit s hs))
  exact ((h.meas j).comp (measurable_prodMk_left (x:=s))).aestronglyMeasurable

def backward (a : Paths.Field Ω) (T : ℝ≥0) (δ : ℝ) (ω : Ω) (z : ℝ × ℝ) :=
  (a (clock ((T:ℝ)+δ) z.1) ω z.2 : ℝ)

def rect (s b : ℝ) :=
  ((volume : Measure ℝ).restrict (Ioc s b)).prod (volume : Measure ℝ)

theorem reverse_integrable (sol : SchemePath D r.scheme γ μ X a) (T : ℝ≥0) (δ : ℝ) :
    ∀ᵐ ω ∂P, Integrable (backward a T δ ω) (rect δ ((T:ℝ)+δ)) := by
  filter_upwards [(regularized_bounds sol (le_refl μ.mass)).1.energy.paths] with ω hw
  have e : (volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip T) =
      ((volume : Measure ℝ).restrict (Ioo 0 (T:ℝ))).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod]
    change (_ : Measure (ℝ × ℝ)).restrict (Ioo (0:ℝ) (T:ℝ) ×ˢ (univ : Set ℝ)) = _
    rw [←Measure.prod_restrict,Measure.restrict_univ]
  have h₁ := (hw T).2.2
  unfold IntegrableOn at h₁
  rw [e] at h₁
  let b := (T:ℝ)+δ
  have hm := ((volume : Measure ℝ).measurePreserving_sub_left b).restrict_preimage
    (measurableSet_Ioo (a:=(0:ℝ)) (b:=(T:ℝ)))
  have he : (fun v : ℝ => b-v) ⁻¹' Ioo 0 (T:ℝ) = Ioo δ b := by
    ext v
    simp only [mem_preimage,mem_Ioo,b]
    constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]
  rw [he,Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hm
  exact (hm.prod (MeasurePreserving.id (volume : Measure ℝ))).integrable_comp_of_integrable h₁

def fieldTest (Q : Shape) (T : ℝ≥0) (δ : ℝ) (a : Paths.Field Ω) (n : ℕ)
    (ω : Ω) (z : ℝ × ℝ) :=
  if clock ((T:ℝ)+δ) z.1 ≤ cut a T n ω then backward a T δ ω z * Q z.1 z.2 else 0

def fieldIntegral (Q : Shape) (T : ℝ≥0) (δ : ℝ) (a : Paths.Field Ω) (n : ℕ)
    (s : ℝ) (ω : Ω) := ∫ z, fieldTest Q T δ a n ω z ∂rect s ((T:ℝ)+δ)

omit m in
theorem Profiles.drift (h : Profiles K e R δ T f q C)
    (hs : s ∈ Icc δ ((T:ℝ)+δ)) (n : ℕ) {ω : Ω}
    (hi : Integrable (backward a T δ ω) (rect δ ((T:ℝ)+δ))) :
    Tendsto (fun j => fieldIntegral (q j) T δ a n s ω) atTop
      (𝓝 (linearCharge K e R δ T a n s ω)) := by
  let b := (T:ℝ)+δ
  let M := rect s b
  have hi' : Integrable (backward a T δ ω) M :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_left hs.1) le_rfl) le_rfl)
  let B := fun z => ‖backward a T δ ω z‖ * C
  have hB : Integrable B M := hi'.norm.mul_const C
  have ha : ∀ᵐ z ∂M, z.1 ∈ Icc δ b :=
    Measure.quasiMeasurePreserving_fst.ae
      ((ae_restrict_mem measurableSet_Ioc).mono fun _ hv => ⟨hs.1.trans hv.1.le,hv.2⟩)
  have hm (j) : AEStronglyMeasurable (fieldTest (q j) T δ a n ω) M := by
    have hk : MeasurableSet {z : ℝ × ℝ | clock b z.1 ≤ cut a T n ω} :=
      measurableSet_le (by unfold clock; fun_prop) measurable_const
    exact (hi'.aestronglyMeasurable.mul (h.heatMeas j).aestronglyMeasurable).indicator hk
  have hb (j) : ∀ᵐ z ∂M, ‖fieldTest (q j) T δ a n ω z‖ ≤ B z := by
    filter_upwards [ha] with z hz
    have hq := h.heatBound j z.1 hz z.2
    unfold B fieldTest
    split
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left hq (norm_nonneg _)
    rw [norm_zero]
    exact mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans hq)
  let G := fieldTest (heat K e R) T δ a n ω
  have hl : ∀ᵐ z ∂M, Tendsto (fun j => fieldTest (q j) T δ a n ω z) atTop (𝓝 (G z)) := by
    have mh : Measurable (Function.uncurry (heat K e R)) := by
      have ms : Measurable (side R) := measurable_const.ite
        (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
      change Measurable (fun z : ℝ × ℝ => heat K e R z.1 z.2)
      unfold heat V square
      fun_prop
    have hs' : MeasurableSet {z : ℝ × ℝ |
        Tendsto (fun j => q j z.1 z.2) atTop (𝓝 (heat K e R z.1 z.2))} :=
      measurableSet_tendsto_fun (l:=atTop) h.heatMeas mh
    have hen : ∀ᵐ z ∂M, Tendsto (fun j => q j z.1 z.2) atTop (𝓝 (heat K e R z.1 z.2)) := by
      apply (Measure.ae_prod_iff_ae_ae hs').mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact h.heatLimit v ⟨hs.1.trans hv.1.le,hv.2⟩
    filter_upwards [hen] with z hz
    unfold G fieldTest
    by_cases hc : clock ((T:ℝ)+δ) z.1 ≤ cut a T n ω
    · simp only [hc,ite_true]
      exact tendsto_const_nhds.mul hz
    simp only [hc,ite_false]
    exact tendsto_const_nhds
  have hgi : Integrable G M := by
    refine hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_
    filter_upwards [hl,ae_all_iff.mpr hb] with z hz hb'
    exact le_of_tendsto' hz.norm hb'
  have he : (∫ z, G z ∂M) = linearCharge K e R δ T a n s ω := by
    refine (integral_prod G hgi).trans ?_
    apply integral_congr_ae
    filter_upwards with v
    unfold G fieldTest linearRate backward
    dsimp only
    split <;> simp
  rw [← he]
  exact tendsto_integral_of_dominated_convergence B hm hB hb hl

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
