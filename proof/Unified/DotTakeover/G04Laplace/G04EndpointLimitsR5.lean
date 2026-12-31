import Unified.DotTakeover.G04Laplace.G04EndpointSurvivorR2
open MeasureTheory Set Filter Unified SheTheorem
open Unified.Theory01.PowerHeat
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
set_option maxHeartbeats 1000000
namespace G04.Dual.Grid
open Smooth

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω} {V : Paths.Process E}
    {R T r a : ℝ≥0} {σ : E → WithTop ℝ≥0} {B : Set Ω} {μ : FiniteMeasure ℝ}

theorem stateExpectation_swap (X₀ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ)
    (hX₀ : Measurable X₀) (hV₀ : Measurable V₀) (A : Set E) (h : ℝ) :
    stateExpectation P Q B A h X₀ V₀ =
      ∫⁻ ω in B, ∫⁻ ζ in A, laplacePair h (X₀ ω) (V₀ ζ) ∂Q ∂P := by
  let g (z : E × Ω) := laplacePair h (X₀ z.2) (V₀ z.1)
  have hm : Measurable (fun z : E × Ω => (h,X₀ z.2,V₀ z.1)) :=
    measurable_const.prodMk ((hX₀.comp measurable_snd).prodMk (hV₀.comp measurable_fst))
  have hg : Measurable g := by
    change Measurable (fun z : E × Ω => (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2) (h,X₀ z.2,V₀ z.1))
    exact @Measurable.comp _ _ _ _ _ _ (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2)
      (fun z : E × Ω => (h,X₀ z.2,V₀ z.1)) laplacePair_meas hm
  change (∫⁻ ζ in A, ∫⁻ ω in B, g (ζ,ω) ∂P ∂Q) =
    ∫⁻ ω in B, ∫⁻ ζ in A, g (ζ,ω) ∂Q ∂P
  exact lintegral_lintegral_swap (μ:=Q.restrict A) (ν:=P.restrict B) (f:=fun ζ ω => g (ζ,ω)) hg.aemeasurable

theorem laplace_read_meas (X₀ : Ω → FiniteMeasure ℝ) (hX₀ : Measurable X₀)
    (ν : FiniteMeasure ℝ) (h : ℝ) :
    Measurable (fun ω => laplacePair h (X₀ ω) ν) := by
  let g (ω : Ω) := (h,X₀ ω,ν)
  have hg : Measurable g := measurable_const.prodMk (hX₀.prodMk measurable_const)
  change Measurable (fun ω : Ω => (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2) (h,X₀ ω,ν))
  exact @Measurable.comp _ _ _ _ _ _ (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2)
    (fun ω : Ω => (h,X₀ ω,ν)) laplacePair_meas hg

theorem laplace_read_joint_meas (X₀ : Ω → FiniteMeasure ℝ) (V₀ : E → FiniteMeasure ℝ)
    (hX₀ : Measurable X₀) (hV₀ : Measurable V₀) (h : ℝ) :
    Measurable (fun z : E × Ω => laplacePair h (X₀ z.2) (V₀ z.1)) := by
  let g (z : E × Ω) := (h,X₀ z.2,V₀ z.1)
  have hg : Measurable g := measurable_const.prodMk ((hX₀.comp measurable_snd).prodMk (hV₀.comp measurable_fst))
  change Measurable (fun z : E × Ω => (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2) (h,X₀ z.2,V₀ z.1))
  exact @Measurable.comp _ _ _ _ _ _ (fun w : ℝ × (FiniteMeasure ℝ × FiniteMeasure ℝ) => laplacePair w.1 w.2.1 w.2.2)
    (fun z : E × Ω => (h,X₀ z.2,V₀ z.1)) laplacePair_meas hg

/-- The genuine finite-probability product dominated convergence for
bounded Laplace factors, including both event restrictions. -/
theorem iterated_laplace_DCT {f : ℕ → E × Ω → ℝ≥0∞} {g : E × Ω → ℝ≥0∞}
    (hf : ∀ n, Measurable (f n)) (hb : ∀ n z, f n z ≤ 1)
    (hlim : ∀ z, Tendsto (fun n => f n z) atTop (𝓝 (g z))) (A : Set E) :
    Tendsto (fun n => ∫⁻ ζ in A, ∫⁻ ω in B, f n (ζ,ω) ∂P ∂Q) atTop
      (𝓝 (∫⁻ ζ in A, ∫⁻ ω in B, g (ζ,ω) ∂P ∂Q)) := by
  apply tendsto_lintegral_of_dominated_convergence (fun _ => (1:ℝ≥0∞))
  · exact fun n => (hf n).lintegral_prod_right' (ν:=P.restrict B)
  · intro n
    exact ae_of_all _ fun ζ => (lintegral_mono (fun ω => hb n (ζ,ω))).trans
      (by rw [lintegral_const,one_mul]; exact ((Measure.le_iff.mp Measure.restrict_le_self) univ MeasurableSet.univ).trans_eq measure_univ)
  · rw [lintegral_const,one_mul]
    exact measure_ne_top _ _
  · filter_upwards with ζ
    apply tendsto_lintegral_of_dominated_convergence (fun _ => (1:ℝ≥0∞))
    · intro n
      exact (hf n).comp measurable_prodMk_left
    · exact fun n => ae_of_all _ fun ω => hb n (ζ,ω)
    · rw [lintegral_const,one_mul]
      exact measure_ne_top _ _
    · exact ae_of_all _ fun ω => hlim (ζ,ω)

theorem init_pair_zeroLag (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hfi : Integrable f)
    (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x))) (ν : FiniteMeasure ℝ) :
    Tendsto (fun n => laplacePair (zeroLag n) ν μ) atTop
      (𝓝 (ENNReal.ofReal (Real.exp (-(∫ x, f x ∂ν.toMeasure))))) := by
  have hp : Tendsto (fun n => pair (zeroLag n) ν μ) atTop (𝓝 (∫ x, f x ∂ν.toMeasure)) := by
    unfold pair
    apply tendsto_integral_of_dominated_convergence (fun _ => ‖f‖)
    · intro n
      exact ((Mild.evolve_bounded μ (zeroLag_pos n)).1.measurable).aestronglyMeasurable
    · exact integrable_const _
    · intro n
      exact ae_of_all _ fun x => by
        rw [Real.norm_of_nonneg (HeatStart.nonneg _ _ _)]
        exact heat_density_const_bound hμ hf f.continuous.measurable hfi (zeroLag_pos n)
          (fun x => (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)) x
    · exact ae_of_all _ fun x => evolve_density_zeroLag hμ hf f.continuous.measurable hfi f.continuous.continuousAt
  exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (Real.continuous_exp.continuousAt.tendsto.comp hp.neg)

theorem initial_state_zeroLag (hX : Adapted F X) (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x)
    (hfi : Integrable f) (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (hV0 : ∀ᵐ ζ ∂Q, V 0 ζ = μ) :
    Tendsto (fun n => stateExpectation P Q B univ (zeroLag n) (X R) (V 0)) atTop
      (𝓝 (∫⁻ ω in B, ENNReal.ofReal (Real.exp (-(∫ x, f x ∂(X R ω).toMeasure))) ∂P)) := by
  let g (n : ℕ) (ω : Ω) := laplacePair (zeroLag n) (X R ω) μ
  let z (ω : Ω) := ENNReal.ofReal (Real.exp (-(∫ x, f x ∂(X R ω).toMeasure)))
  have he (n : ℕ) : stateExpectation P Q B univ (zeroLag n) (X R) (V 0) =
      ∫⁻ ω in B, g n ω ∂P := by
    unfold stateExpectation
    rw [Measure.restrict_univ]
    have he' : (∫⁻ ζ, ∫⁻ ω in B, laplacePair (zeroLag n) (X R ω) (V 0 ζ) ∂P ∂Q) =
        ∫⁻ ζ, ∫⁻ ω in B, g n ω ∂P ∂Q := by
      apply lintegral_congr_ae
      filter_upwards [hV0] with ζ hz
      change (∫⁻ ω in B, laplacePair (zeroLag n) (X R ω) (V 0 ζ) ∂P) = _
      rw [hz]
    rw [he',lintegral_const,measure_univ,mul_one]
  have hg (n : ℕ) : Measurable (g n) := laplace_read_meas (X R) ((hX R).mono (F.le _) le_rfl) μ (zeroLag n)
  have hl : Tendsto (fun n => ∫⁻ ω in B, g n ω ∂P) atTop (𝓝 (∫⁻ ω in B, z ω ∂P)) := by
    apply tendsto_lintegral_of_dominated_convergence (fun _ => (1:ℝ≥0∞)) hg
    · exact fun n => ae_of_all _ fun ω => laplacePair_le_one _ _ _
    · rw [lintegral_const,one_mul]
      exact measure_ne_top _ _
    · exact ae_of_all _ fun ω => init_pair_zeroLag f hf hfi hμ (X R ω)
  simp_rw [he]
  exact hl

theorem smoothed_terminal_zeroLag (hX : Adapted F X) (hV : Adapted G V) (ha : 0 < a) :
    Tendsto (fun n => stateExpectation P Q B (aliveEvent σ T) (zeroLag n+(a:ℝ)) (X r) (V T))
      atTop (𝓝 (stateExpectation P Q B (aliveEvent σ T) a (X r) (V T))) := by
  let f (n : ℕ) (z : E × Ω) := laplacePair (zeroLag n+(a:ℝ)) (X r z.2) (V T z.1)
  let g (z : E × Ω) := laplacePair a (X r z.2) (V T z.1)
  have hm (n : ℕ) : Measurable (f n) := laplace_read_joint_meas (X r) (V T)
    ((hX r).mono (F.le _) le_rfl) ((hV T).mono (G.le _) le_rfl) _
  have hl (z : E × Ω) : Tendsto (fun n => f n z) atTop (𝓝 (g z)) := by
    have hz : Tendsto (fun n => zeroLag n+(a:ℝ)) atTop (𝓝 (a:ℝ)) := by
      have hz0 : Tendsto zeroLag atTop (𝓝 0) := by
        unfold zeroLag
        simpa only [one_div,zero_pow (by decide : (2:ℕ) ≠ 0)] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 2
      simpa only [zero_add] using hz0.add_const (a:ℝ)
    have hp := pair_tendsto (NNReal.coe_pos.mpr ha) hz
      (tendsto_const_nhds (x:=X r z.2)) (tendsto_const_nhds (x:=V T z.1))
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp hp.neg)
  exact iterated_laplace_DCT hm (fun n z => laplacePair_le_one _ _ _) hl (aliveEvent σ T)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.stateExpectation_swap
#print axioms G04.Dual.Grid.init_pair_zeroLag
#print axioms G04.Dual.Grid.initial_state_zeroLag
#print axioms G04.Dual.Grid.smoothed_terminal_zeroLag
