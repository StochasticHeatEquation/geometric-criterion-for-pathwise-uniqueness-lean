import DotL11CommonDrift

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 430000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- Time is now forward. Only the density on the open physical strip
is needed. No evaluation of that density at a random endpoint occurs. -/
theorem density_integrable (sol : SchemePath D r.scheme γ μ X a) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Integrable (ClockRoot.realField a ω) (rect 0 T) := by
  filter_upwards [(regularized_bounds sol (le_refl μ.mass)).1.energy.paths] with ω hw
  have hi := (hw T).2.2
  have e : (volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip T) =
      rect 0 T := by
    rw [Measure.volume_eq_prod,rect,←Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    change (_ : Measure (ℝ × ℝ)).restrict (Ioo (0:ℝ) (T:ℝ) ×ˢ (univ : Set ℝ)) = _
    rw [←Measure.prod_restrict,Measure.restrict_univ]
  unfold IntegrableOn at hi
  rw [e] at hi
  exact hi

def weightedTest (Q : Shape) (b : ℝ) (a : Paths.Field Ω) (ω : Ω) (z : ℝ × ℝ) :=
  ClockRoot.realField a ω z * Q (b-z.1) z.2

theorem time_member (ht : t ≤ T) :
    (T:ℝ)+δ-t ∈ Icc δ ((T:ℝ)+δ) :=
  ⟨by linarith only [NNReal.coe_le_coe.mpr ht],sub_le_self _ (NNReal.coe_nonneg _)⟩

omit m in
theorem Profiles.forward (h : Profiles K e R δ T f q C)
    (ht : t ≤ T) {ω : Ω}
    (hi : Integrable (ClockRoot.realField a ω) (rect 0 T)) :
    (∀ j, IntegrableOn (spaceRate (q j) ((T:ℝ)+δ) a ω) (Ioc (0:ℝ) t)) ∧
    IntegrableOn (spaceRate (heat K e R) ((T:ℝ)+δ) a ω) (Ioc (0:ℝ) t) ∧
    Tendsto (fun j => ∫ v in Ioc (0:ℝ) t, spaceRate (q j) ((T:ℝ)+δ) a ω v)
      atTop (𝓝 (∫ v in Ioc (0:ℝ) t, spaceRate (heat K e R) ((T:ℝ)+δ) a ω v)) := by
  let b := (T:ℝ)+δ
  let M := rect 0 t
  let w := fun Q => weightedTest Q b a ω
  let B := fun z => ‖ClockRoot.realField a ω z‖ * C
  have h₁ : Integrable (ClockRoot.realField a ω) M :=
    hi.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)) le_rfl) le_rfl)
  have hB : Integrable B M := h₁.norm.mul_const C
  have mt : Measurable (fun z : ℝ × ℝ => (b-z.1,z.2)) := by fun_prop
  have hr (v) (hv : v ∈ Ioc (0:ℝ) (t:ℝ)) : b-v ∈ Icc δ b := by
    unfold b
    exact ⟨by linarith only [hv.2,NNReal.coe_le_coe.mpr ht],sub_le_self _ hv.1.le⟩
  have hm (j) : AEStronglyMeasurable (w (q j)) M :=
    h₁.aestronglyMeasurable.mul ((h.heatMeas j).comp mt).aestronglyMeasurable
  have hb (j) : ∀ᵐ z ∂M, ‖w (q j) z‖ ≤ B z := by
    have hfst : ∀ᵐ z ∂M, b-z.1 ∈ Icc δ b :=
      Measure.quasiMeasurePreserving_fst.ae ((ae_restrict_mem measurableSet_Ioc).mono hr)
    filter_upwards [hfst] with z hz
    unfold w weightedTest B
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (h.heatBound j _ hz z.2) (norm_nonneg _)
  have hj (j) : Integrable (w (q j)) M := hB.mono' (hm j) (hb j)
  have hl : ∀ᵐ z ∂M, Tendsto (fun j => w (q j) z) atTop (𝓝 (w (heat K e R) z)) := by
    have mh : Measurable (Function.uncurry (heat K e R)) := by
      have ms : Measurable (side R) := measurable_const.ite
        (measurableSet_lt measurable_const continuous_abs.measurable) measurable_const
      change Measurable (fun z : ℝ × ℝ => heat K e R z.1 z.2)
      unfold heat V square
      fun_prop
    have mm₀ : MeasurableSet {z : ℝ × ℝ |
        Tendsto (fun j => q j z.1 z.2) atTop (𝓝 (heat K e R z.1 z.2))} :=
      measurableSet_tendsto_fun (l:=atTop) h.heatMeas mh
    have mm : MeasurableSet {z : ℝ × ℝ |
        Tendsto (fun j => q j (b-z.1) z.2) atTop (𝓝 (heat K e R (b-z.1) z.2))} :=
      mt mm₀
    have hq : ∀ᵐ z ∂M,
        Tendsto (fun j => q j (b-z.1) z.2) atTop (𝓝 (heat K e R (b-z.1) z.2)) := by
      apply (Measure.ae_prod_iff_ae_ae mm).mpr
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with v hv
      exact h.heatLimit _ (hr v hv)
    filter_upwards [hq] with z hz
    exact tendsto_const_nhds.mul hz
  have hw : Integrable (w (heat K e R)) M := by
    refine hB.mono' (aestronglyMeasurable_of_tendsto_ae _ hm hl) ?_
    filter_upwards [hl,ae_all_iff.mpr hb] with z hz hb'
    exact le_of_tendsto' hz.norm hb'
  refine ⟨fun j => (hj j).integral_prod_left,hw.integral_prod_left,?_⟩
  have hx := tendsto_integral_of_dominated_convergence B hm hB hb hl
  unfold M rect at hx
  rw [integral_prod _ hw] at hx
  exact hx.congr' (Eventually.of_forall fun j => integral_prod _ (hj j))

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
