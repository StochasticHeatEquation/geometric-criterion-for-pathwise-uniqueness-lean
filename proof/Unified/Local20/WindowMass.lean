import Unified.Local20.WindowFatou

/-! The mass estimate at arbitrary finite stopping times follows by
integrating the stopped heat profile, followed by upper grid approximation. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Stable Mild HeatStart
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {T : ℝ≥0} {g : Mild.Test} {I : ℝ≥0 → Ω → ℝ}
open ProbabilityTheory

theorem heat_lintegral (μ : FiniteMeasure ℝ) {r : ℝ} (hr : 0 < r) :
    (∫⁻ y, ENNReal.ofReal (evolve μ r y)) = ENNReal.ofReal ((μ : Measure ℝ).real univ) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ hr)
    (ae_of_all _ (HeatStart.nonneg μ r)),HeatStart.mass μ hr]

omit [IsProbabilityMeasure P] [F.IsRightContinuous] in
theorem measurable_start_heat (hτ : Stopped F τ)
    (hX : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) (r : ℝ) :
    Measurable (fun z : Ω × ℝ => evolve (X (τ z.1) z.1) (r - τ z.1) z.2) := by
  have hm := (Shift.read_stopping hτ hX hc).mono hτ.measurableSpace_le le_rfl
  have ht := (Shift.initial_measurable hτ).mono ((Shift.filtration hτ).le _) le_rfl
  have hx : Measurable (fun z : Ω × ℝ => X (τ z.1) z.1) := hm.comp measurable_fst
  let hK : ∀ n, IsFiniteKernel (clipKernel hx n) := clipFinite hx
  have hh : Measurable (fun p : (Ω × ℝ) × ℝ => heatKernel (r-τ p.1.1) (p.1.2-p.2)) :=
    measurable_heat.comp ((measurable_const.sub (NNReal.continuous_coe.measurable.comp
      (ht.comp measurable_fst.fst))).prodMk (measurable_fst.snd.sub measurable_snd))
  apply measurable_of_tendsto_metrizable (fun n =>
    (hh.stronglyMeasurable.integral_kernel_prod_right' (κ := clipKernel hx n)).measurable)
  apply tendsto_pi_nhds.mpr
  intro z
  apply tendsto_const_nhds.congr'
  filter_upwards [clipEventually hx z] with n hn
  simp only [hn,evolve]

theorem mass_grid (px : Stable.LocalSolution D γ μ X u)
    (hτ : Stopped F τ) (hf : (range τ).Countable) (ht : ∀ ω, τ ω ≤ T) :
    (∫⁻ ω, ENNReal.ofReal ((X (τ ω) ω : Measure ℝ).real univ) ∂P) ≤
      ENNReal.ofReal ((μ : Measure ℝ).real univ) := by
  let r := (T:ℝ)+1
  have hr : (T:ℝ) < r := lt_add_one _
  have he (ω) := heat_lintegral (X (τ ω) ω)
    (sub_pos.mpr ((NNReal.coe_le_coe.mpr (ht ω)).trans_lt hr))
  have hm := measurable_start_heat hτ px.paths.adapted px.paths.cadlag r
  simp_rw [← he]
  rw [lintegral_lintegral_swap hm.ennreal_ofReal.aemeasurable,
    ← heat_lintegral μ (T.coe_nonneg.trans_lt hr)]
  exact lintegral_mono (smooth_bound px hτ hf ht hr)

def grid (τ : Ω → ℝ≥0) (n : ℕ) (ω : Ω) := min (Shift.up τ n ω) (n:ℝ≥0)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem grid_stop (hτ : Stopped F τ) (n : ℕ) : Stopped F (grid τ n) := by
  unfold Stopped grid
  simp_rw [WithTop.coe_min]
  exact (Shift.up_stop hτ n).min_const (n:ℝ≥0)

omit m in
theorem grid_count (τ : Ω → ℝ≥0) (n : ℕ) : (range (grid τ n)).Countable :=
  ((Shift.up_count τ n).image (fun x => min x (n:ℝ≥0))).mono
    (by rintro _ ⟨ω,rfl⟩; exact ⟨_,mem_range_self ω,rfl⟩)

omit m in
theorem grid_limit (τ : Ω → ℝ≥0) (ω : Ω) :
    Tendsto (fun n => grid τ n ω) atTop (𝓝[≥] (τ ω)) := by
  have he : (fun n => Shift.up τ n ω) =ᶠ[atTop] (fun n => grid τ n ω) := by
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (τ ω+1))]
      with n hn
    exact (min_eq_left ((Shift.up_hi τ n ω).trans
      ((add_le_add_right (div_le_self zero_le_one le_add_self) _).trans hn))).symm
  exact (tendsto_nhdsWithin_iff.mpr ⟨Shift.up_limit τ ω,
    Eventually.of_forall (fun n => Shift.up_lo τ n ω)⟩).congr' he

theorem mass_stop (px : Stable.LocalSolution D γ μ X u) (hτ : Stopped F τ) :
    Mass P X τ ∧ (∫ ω, (X (τ ω) ω : Measure ℝ).real univ ∂P) ≤ (μ : Measure ℝ).real univ := by
  have hm {s : Ω → ℝ≥0} (hs : Stopped F s) :
      Measurable (fun ω => (X (s ω) ω : Measure ℝ).real univ) :=
    (Measure.measurable_coe MeasurableSet.univ |>.comp (measurable_subtypeVal.comp
      ((Shift.read_stopping hs px.paths.adapted px.paths.cadlag).mono hs.measurableSpace_le
        le_rfl))).ennreal_toReal
  have hb : (∫⁻ ω, ENNReal.ofReal ((X (τ ω) ω : Measure ℝ).real univ) ∂P) ≤
      ENNReal.ofReal ((μ : Measure ℝ).real univ) := by
    refine bound_fatou (V := fun n ω => ENNReal.ofReal ((X (grid τ n ω) ω : Measure ℝ).real univ))
      (fun n => (hm (grid_stop hτ n)).ennreal_ofReal.aemeasurable)
      (fun n => mass_grid px (grid_stop hτ n) (grid_count τ n) (T := n) (fun _ => min_le_right ..)) ?_
    filter_upwards [px.paths.cadlag] with ω hw
    have he := (continuousWithinAt_Ioi_iff_Ici.mp (hw.isRightContinuous _)).tendsto.comp
      (grid_limit τ ω)
    simpa only [Function.comp_def,Measure.real,← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]
      using (ENNReal.continuous_ofReal.tendsto _).comp
        (((NNReal.continuous_coe.comp FiniteMeasure.continuous_mass).tendsto _).comp he)
  have hn : 0 ≤ᵐ[P] (fun ω => (X (τ ω) ω : Measure ℝ).real univ) :=
    ae_of_all _ (fun _ => measureReal_nonneg)
  have hi := (hasFiniteIntegral_iff_ofReal hn).mpr (hb.trans_lt ENNReal.ofReal_lt_top)
  have hI : Integrable (fun ω => (X (τ ω) ω : Measure ℝ).real univ) P :=
    ⟨(hm hτ).aestronglyMeasurable,hi⟩
  exact ⟨hI,(ENNReal.ofReal_le_ofReal_iff measureReal_nonneg).mp
    ((ofReal_integral_eq_lintegral_ofReal hI hn).trans_le hb)⟩

end Unified.Local20.Window
#check Unified.Local20.Window.mass_stop
#print axioms Unified.Local20.Window.mass_stop
