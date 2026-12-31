import Unified.Theory09.VectorBudget

open MeasureTheory Filter Set Unified.Stable
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09
open ProbabilityTheory

variable {ι : Type*} [Fintype ι] {φ : (ι → ℝ) → ℝ} {B : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
    {θ : Ω → ℝ≥0} {T : ℝ≥0} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {γ : ℝ} {f g : ℝ → ℝ}
variable {b : ι → ℝ → ℝ}
open Laplace

def markError (X : Paths.Process Ω) (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ)
    (φ : (ι → ℝ) → ℝ) (ω : Ω) (p : Point) :=
  vectorError φ (pastVector X b ω p) (markVector γ u b (ω,p))

def bandError (D : MarkedPRM a P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (θ : Ω → ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (b : ι → ℝ → ℝ)
    (φ : (ι → ℝ) → ℝ) (n : ℕ) (ω : Ω) (p : Point) :=
  vectorError φ (pastBand D μ X θ γ u b n ω p) (markBand a θ γ u b n (ω,p))

def atomError (X : Paths.Process Ω) (b : ι → ℝ → ℝ)
    (φ : (ι → ℝ) → ℝ) (ω : Ω) (p : Point) :=
  φ (currentVector X b ω p) - φ (pastVector X b ω p) -
    fderiv ℝ φ (pastVector X b ω p) (currentVector X b ω p - pastVector X b ω p)

theorem vectorError_dom (h : BoundedDerivatives φ B) (y z : ι → ℝ) {d : ℝ}
    (hd : ‖z‖ ≤ d) :
    ‖vectorError φ y z‖ ≤ (2*B) * (Stable.cost d).toReal := by
  have hB := (norm_nonneg _).trans (h.first y)
  have he : |‖z‖| ≤ |d| := by
    rw [abs_of_nonneg (norm_nonneg _)]
    exact hd.trans (le_abs_self _)
  exact (vectorError_bound h y z).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (cost_finite _) (cost_mon he)) (by positivity))

def errorConvergence (M : Measure Point) (s : ℝ≥0)
    (Y : ℕ → Point → ℝ) (Z : Point → ℝ) : Prop :=
  IntegrableOn Z (before s) M ∧ (∀ n, IntegrableOn (Y n) (before s) M) ∧
  Tendsto (fun n => ∫ p in before s, |Y n p - Z p| ∂M) atTop (𝓝 0)

theorem vectorError_meas {α : Type*} [MeasurableSpace α] {Y Z : α → ι → ℝ}
    {R : (ι → ℝ) → (ι → ℝ) → ℝ}
    (h : Continuous (Function.uncurry R)) (hy : Measurable Y) (hz : Measurable Z) :
    Measurable (fun p => R (Y p) (Z p)) :=
  h.measurable.comp (hy.prodMk hz)

omit [Fintype ι] in
theorem vectorError_tendsto {Y Z : ℕ → ι → ℝ} {y z : ι → ℝ}
    {R : (ι → ℝ) → (ι → ℝ) → ℝ}
    (h : Continuous (Function.uncurry R))
    (hy : Tendsto Y atTop (𝓝 y)) (hz : Tendsto Z atTop (𝓝 z)) :
    Tendsto (fun n => R (Y n) (Z n)) atTop (𝓝 (R y z)) :=
  (h.tendsto (y,z)).comp (hy.prodMk_nhds hz)

set_option maxHeartbeats 600000 in
theorem vector_remove [F.IsComplete P] [F.IsRightContinuous] (S : LocalSolution D γ μ X u)
    (hθ : IsStoppingTime F (fun ω => (θ ω : WithTop ℝ≥0))) (ht : ∀ ω, θ ω ≤ T)
    (hb : ∀ i, Gaussian.IsTest (b i)) :
    ∃ j : ℕ → ℕ, StrictMono j ∧ ∀ᵐ ω ∂P, ∀ t ≤ θ ω,
      ∀ M ∈ ({D.N ω,intensity a} : Set (Measure Point)),
      ∀ (φ : (ι → ℝ) → ℝ) (B : ℝ), BoundedDerivatives φ B →
      errorConvergence M t (fun n => bandError D μ X θ γ u b φ (j n) ω)
        (markError X γ u b φ ω) := by
  obtain ⟨j,hj,hu⟩ := joint_band_ucp S hθ ht hb
  have hzero := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  refine ⟨j,hj,?_⟩
  filter_upwards [hu,ae_all_iff.mpr fun i => bandRead_meas S hθ (hb i),
    S.paths.cadlag,jumpSize_int S hb,hzero] with ω hw hm hx hc hz t ht' M hM φ B h
  let ν := M.restrict (before t)
  let w := fun p => (2*B) * (Stable.cost (jumpSize γ u b (ω,p))).toReal
  let Y := fun n => bandError D μ X θ γ u b φ (j n) ω
  let Z := markError X γ u b φ ω
  have hi : Integrable w ν := (hc t M hM).integrable.const_mul _
  have hp : ∀ᵐ p ∂ν, 0 < p.1 ∧ p.1 ≤ θ ω := by
    have he : M {p : Point | p.1 = 0} = 0 := by
      simp only [mem_insert_iff,mem_singleton_iff] at hM
      rcases hM with rfl|rfl
      · exact hz
      · exact time_fibre_null a 0
    filter_upwards [ae_restrict_mem (before_meas t),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp he)] with p h h'
    exact ⟨lt_of_le_of_ne bot_le (Ne.symm h'),le_trans h ht'⟩
  have hZ : Measurable Z := by
    have hy : Measurable (pastVector X b ω) := Measurable.of_eval fun i => beforeMark_meas hx (hb i)
    have hz' : Measurable (fun p => markVector γ u b (ω,p)) :=
      Measurable.of_eval fun i => markField_measurable S.paths.predictable γ
        (hb i).1.continuous.measurable ω
    exact vectorError_meas (vectorError_cont h) hy hz'
  have hY (n) : Measurable (Y n) := by
    have hy : Measurable (pastBand D μ X θ γ u b (j n) ω) :=
      Measurable.of_eval fun i => (hm i _).comp measurable_fst
    have hz' : Measurable (fun p => markBand a θ γ u b (j n) (ω,p)) :=
      Measurable.of_eval fun i =>
        (bandTest_simple S hθ (hb i) _).pred.measurable.comp measurable_prodMk_left
    exact vectorError_meas (vectorError_cont h) hy hz'
  have h₁ (n) : ∀ᵐ p ∂ν, ‖Y n p‖ ≤ w p :=
    hp.mono fun p hv => vectorError_dom h _ _ (band_jump_control S hb θ ω p hv.2 _)
  have h₂ (p) : ‖Z p‖ ≤ w p := vectorError_dom h _ _ le_rfl
  refine ⟨hi.mono' hZ.aestronglyMeasurable (ae_of_all _ h₂),
    fun n => hi.mono' (hY n).aestronglyMeasurable (h₁ n),?_⟩
  change Tendsto (fun n => ∫ p, |Y n p - Z p| ∂ν) atTop (𝓝 0)
  have h0 : (0:ℝ) = ∫ _ : Point, (0:ℝ) ∂ν := by simp
  rw [h0]
  refine tendsto_integral_of_dominated_convergence _ (fun n =>
    (continuous_abs.measurable.comp ((hY n).sub hZ)).aestronglyMeasurable) (hi.add hi) ?_ ?_
  · intro n
    filter_upwards [h₁ n] with p hn
    rw [Real.norm_eq_abs,abs_abs,← Real.norm_eq_abs]
    exact (norm_sub_le ..).trans (add_le_add hn (h₂ p))
  · filter_upwards [hp] with p hpt
    have hy : Tendsto (fun n => pastBand D μ X θ γ u b (j n) ω p) atTop
        (𝓝 (pastVector X b ω p)) := by
      rw [tendsto_iff_dist_tendsto_zero]
      exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
        (hw.mono fun n hn => by rw [dist_eq_norm]; exact hn p hpt.1 hpt.2)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    have hz' := (band_jump_limit S hb θ ω p hpt.2).comp hj.tendsto_atTop
    have he : Tendsto (fun n => Y n p) atTop (𝓝 (Z p)) :=
      vectorError_tendsto (vectorError_cont h) hy hz'
    simpa using (he.sub_const (Z p)).abs

end Unified.Theory09
