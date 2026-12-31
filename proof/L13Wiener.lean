import L13Analytic

/- Wiener representation at every starting point, and the positive-lag
   limit of a bounded continuous observation at zero, including boundary. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Analytic
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
set_option maxHeartbeats 750000

def window (D : Domain) : Window := match D with
  | none => whole
  | some I => openInterval I

lemma domain (D : Domain) : (window D).V = spatialDomain D := by cases D <;> rfl

variable {D : Domain} {τ x C : ℝ} {f : ℝ → ℝ}

lemma transition (hD : ValidDomain D) (hτ : 0 < τ) (x : ℝ) :
    volume.withDensity (fun y => ENNReal.ofReal (analyticKernel D τ x y)) =
      (window D).trans canonicalWiener (τ,x) := by
  cases D with
  | none => exact (Window.free_law canonicalWiener canonicalWiener_brownian (τ,x) hτ).symm
  | some I =>
    have he := law_eq (hD I rfl) (Real.toNNReal_pos.mpr hτ) x
    unfold law at he
    rw [Real.coe_toNNReal _ hτ.le] at he
    exact he

def observe (D : Domain) (f : ℝ → ℝ) (x τ : ℝ) (w : Traj) :=
  ((window D).live (τ,x)).indicator (fun w => f (endpoint (τ,x) w)) w

lemma observe_meas (D : Domain) (hf : Measurable f) (x τ : ℝ) :
    Measurable (observe D f x τ) :=
  (hf.comp (Window.eval_meas (τ,x))).indicator ((window D).live_meas _)

lemma observe_bound (D : Domain) (hC : 0 ≤ C) (hf : ∀ y, ‖f y‖ ≤ C) (x τ : ℝ) (w : Traj) :
    ‖observe D f x τ w‖ ≤ C := by
  by_cases h : w ∈ (window D).live (τ,x)
  · rw [observe,indicator_of_mem h]
    exact hf _
  rw [observe,indicator_of_notMem h,norm_zero]
  exact hC

lemma mean (hD : ValidDomain D) (hτ : 0 < τ) (hf : Measurable f) (x : ℝ) :
    (∫ y, analyticKernel D τ x y * f y) = ∫ w, observe D f x τ w ∂canonicalWiener := by
  have hm : Measurable (fun y => ENNReal.ofReal (analyticKernel D τ x y)) :=
    ((analyticKernel_joint D).comp ((measurable_const (a:=(τ,x))).prodMk measurable_id)).ennreal_ofReal
  have he := integral_withDensity_eq_integral_toReal_smul (μ:=volume) hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  rw [transition hD hτ x] at he
  simp only [ENNReal.toReal_ofReal (nonneg hD hτ x _),smul_eq_mul] at he
  rw [← he]
  change (∫ y, f y ∂(canonicalWiener.restrict ((window D).live (τ,x))).map
    (endpoint (τ,x))) = _
  rw [integral_map (Window.eval_meas _).aemeasurable hf.aestronglyMeasurable,
    ← integral_indicator ((window D).live_meas _)]
  rfl

lemma observe_zero (V : Window) (x : ℝ) (w : Traj) (hw : w 0 = 0)
    {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0)) :
    ∀ᶠ n in atTop, w ∈ V.live (d n,x) ↔ x ∈ V.V := by
  by_cases hx : x ∈ V.V
  · have he : ∀ᶠ u in 𝓝 (0:ℝ≥0), x + w u ∈ V.V :=
      ((continuous_const.add w.continuous).tendsto (0:ℝ≥0)).eventually
        (V.opened.mem_nhds (by simpa [hw] using hx))
    obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp he
    have hz := (continuous_real_toNNReal.tendsto (0:ℝ)).comp hd
    rw [Real.toNNReal_zero] at hz
    filter_upwards [hz.eventually (Metric.ball_mem_nhds _ hδ)] with n hn
    refine iff_of_true ((V.live_iff _ _).mpr ?_) hx
    intro s hs
    have he' : dist (d n).toNNReal 0 < δ := hn
    apply h
    change dist ((d n).toNNReal:ℝ) (0:ℝ) < δ at he'
    change dist (s:ℝ) (0:ℝ) < δ
    simp only [Real.dist_eq,sub_zero,abs_of_nonneg (NNReal.coe_nonneg _)] at he' ⊢
    exact (NNReal.coe_le_coe.mpr hs).trans_lt he'
  filter_upwards with n
  refine iff_of_false (fun h => hx ?_) hx
  have hh := (V.live_iff _ _).mp h 0 bot_le
  simpa [hw] using hh

theorem row_zero (hD : ValidDomain D) (hf : Continuous f) (hC : 0 ≤ C)
    (hb : ∀ y, ‖f y‖ ≤ C) (x : ℝ) {d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hp : ∀ n, 0 < d n) :
    Tendsto (fun n => ∫ y, analyticKernel D (d n) x y * f y) atTop
      (𝓝 ((spatialDomain D).indicator f x)) := by
  have he : ∀ᵐ w ∂canonicalWiener, Tendsto (fun n => observe D f x (d n) w) atTop
      (𝓝 ((spatialDomain D).indicator f x)) := by
    filter_upwards [canonicalWiener_brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with w hw
    have hv := observe_zero (window D) x w hw hd
    rw [domain] at hv
    by_cases hx : x ∈ spatialDomain D
    · rw [indicator_of_mem hx]
      have ht := (continuous_real_toNNReal.tendsto (0:ℝ)).comp hd
      rw [Real.toNNReal_zero] at ht
      have hu := ((w.continuous.tendsto _).comp ht).const_add x
      rw [hw,add_zero] at hu
      apply ((hf.tendsto x).comp hu).congr'
      filter_upwards [hv] with n hn
      unfold observe
      rw [indicator_of_mem (hn.mpr hx)]
      rfl
    rw [indicator_of_notMem hx]
    apply tendsto_const_nhds.congr'
    filter_upwards [hv] with n hn
    unfold observe
    rw [indicator_of_notMem (mt hn.mp hx)]
  have hc := tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => (observe_meas D hf.measurable x (d n)).aestronglyMeasurable) (integrable_const C)
    (fun n => ae_of_all _ fun w => observe_bound D hC hb x (d n) w) he
  rw [integral_const,probReal_univ,one_smul] at hc
  exact hc.congr' (Eventually.of_forall fun n => (mean hD (hp n) hf.measurable x).symm)

end OrderChain.Analytic
#check OrderChain.Analytic.row_zero
#print axioms OrderChain.Analytic.row_zero
