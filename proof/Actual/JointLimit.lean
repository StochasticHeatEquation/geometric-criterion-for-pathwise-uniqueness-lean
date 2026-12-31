import Actual.Fixed
open MeasureTheory Set Filter SheTheorem Unified Unified.Mild SHEClosed.Joint
  SHEClosed.Conditional SHEClosed.Weighted
open scoped ENNReal NNReal Topology
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    {T : ℝ≥0} {k γ : ℝ} {qs : Set ℝ} {C : ℝ → ℝ}

omit [IsProbabilityMeasure P] in
theorem mean_norm {g : Ω → ℝ} {c : ℝ} (hi : Integrable g P) (hn : ∀ ω, 0 ≤ g ω)
    (he : (∫ ω, g ω ∂P) = c) : (∫⁻ ω, ‖g ω‖ₑ ∂P) = ENNReal.ofReal c := by
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  exact lintegral_congr fun ω => Real.eNorm_of_nonneg (hn ω)

omit m in
theorem mean_mass (μ : FiniteMeasure ℝ) (ht : 0 < T) :
    (∫⁻ x, ENNReal.ofReal (HeatStart.evolve μ T x)) ≠ ∞ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ (NNReal.coe_pos.mpr ht))
    (ae_of_all _ (HeatStart.nonneg _ _))]
  exact ENNReal.ofReal_ne_top

theorem profile_aemass (ha : Adapted F X) (ht : 0 < T)
    (h : ∀ x, TerminalResult P X μ ht x k γ qs C) :
    ∀ᵐ ω ∂P, Integrable (fun x => (profile X ht x ω : ℝ)) := by
  have hu : Measurable (fun p : ℝ × Ω => (profile X ht p.1 p.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl)
  have hi : Integrable (fun p : ℝ × Ω => (profile X ht p.1 p.2 : ℝ)) (volume.prod P) := by
    refine ⟨hu.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    rw [lintegral_prod _ hu.eNorm.aemeasurable]
    simp_rw [fun x => mean_norm (h x).integrable (fun _ => NNReal.coe_nonneg _) (h x).mean]
    exact (mean_mass μ ht).lt_top
  exact hi.prod_left_ae

omit [IsProbabilityMeasure P] in
theorem spatial_subseq {E : ℕ → ℝ × Ω → ℝ} (hm : ∀ n, Measurable (E n))
    (hlim : Tendsto (fun n => ∫⁻ ω, ∫⁻ x, ‖E n (x,ω)‖ₑ ∂volume ∂P) atTop (𝓝 0)) :
    ∃ u : ℕ → ℕ, StrictMono u ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, |E (u n) (x,ω)|) atTop (𝓝 0) := by
  let Z (n) (ω : Ω) := (∫⁻ x, ‖E n (x,ω)‖ₑ).toReal
  have hz : TendstoInMeasure P Z atTop (fun _ => (0:ℝ)) := by
    apply tendstoInMeasure_of_tendsto_eLpNorm (p:=1) one_ne_zero
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim (fun _ => zero_le) ?_
    intro n
    change eLpNorm (Z n - 0) 1 P ≤ _
    have hZ : Measurable (Z n) := ((hm n).eNorm.lintegral_prod_left' (μ:=volume)).ennreal_toReal
    rw [sub_zero,eLpNorm_one_eq_lintegral_eNorm hZ.aestronglyMeasurable]
    exact lintegral_mono fun ω => by
      unfold Z
      rw [Real.eNorm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
  obtain ⟨u,hu,hc⟩ := hz.exists_seq_tendsto_ae
  refine ⟨u,hu,?_⟩
  filter_upwards [hc] with ω hw
  refine hw.congr fun n => ?_
  have hme : Measurable (fun x => E (u n) (x,ω)) :=
    (hm (u n)).comp (measurable_prodMk_right (y:=ω))
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => abs_nonneg (E (u n) (x,ω)))
    (continuous_abs.measurable.comp hme).aestronglyMeasurable]
  simp only [Z,Real.eNorm_eq_ofReal_abs]

theorem profile_L1 (ha : Adapted F X) (ht : 0 < T)
    (h : ∀ x, TerminalResult P X μ ht x k γ qs C)
    (hb : ∀ s < T, ∀ x, (∫ ω, back X T x s ω ∂P) = HeatStart.evolve μ T x) :
    ∃ s : ℕ → ℝ≥0, (∀ n, s n < T) ∧ Tendsto s atTop (𝓝[<] T) ∧
      ∀ᵐ ω ∂P, Tendsto (fun n => ∫ x, |back X T x (s n) ω - (profile X ht x ω : ℝ)|) atTop (𝓝 0) := by
  obtain ⟨s,hs,hl⟩ := approach ht
  let R (n : ℕ) (x : ℝ) (ω : Ω) := ‖back X T x (s n) ω - (profile X ht x ω : ℝ)‖ₑ
  have hU : Measurable (fun p : ℝ × Ω => (profile X ht p.1 p.2 : ℝ)) :=
    NNReal.continuous_coe.measurable.comp
      ((profile_measurable ha ht).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl)
  have hA (n) : Measurable (fun p : ℝ × Ω => back X T p.1 (s n) p.2) :=
    (back_measurable ha (hs n)).mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  have hr (n) : Measurable (Function.uncurry (R n)) := ((hA n).sub hU).eNorm
  have hlim : Tendsto (fun n => ∫⁻ ω, ∫⁻ x, R n x ω ∂volume ∂P) atTop (𝓝 0) := by
    let b := fun x => ENNReal.ofReal (HeatStart.evolve μ T x)
    have hbi : (∫⁻ x, b x + b x) ≠ ∞ := by
      have hbm : Measurable b := (show Continuous (HeatStart.evolve μ T) from
        continuous_iff_continuousAt.mpr fun x =>
          (HeatStart.joint_continuous μ ht x).comp (f:=fun y => ((T:ℝ),y))
            (continuous_const.prodMk continuous_id).continuousAt).measurable.ennreal_ofReal
      rw [lintegral_add_left hbm]
      exact ENNReal.add_ne_top.mpr ⟨mean_mass μ ht,mean_mass μ ht⟩
    have hd := tendsto_lintegral_of_dominated_convergence (fun x => b x + b x)
      (fun n => (hr n).lintegral_prod_right' (ν:=P)) (f:=fun _ => 0) (μ:=volume)
      (fun n => ae_of_all _ fun x => by
        refine (lintegral_mono (fun ω => show R n x ω ≤ ‖back X T x (s n) ω‖ₑ +
          ‖(profile X ht x ω : ℝ)‖ₑ from eNorm_sub_le)).trans ?_
        rw [lintegral_add_left' ((h x).before _ (hs n)).aestronglyMeasurable.aemeasurable.eNorm,
          mean_norm ((h x).before _ (hs n)) (fun ω => HeatStart.nonneg (X (s n) ω) _ x) (hb _ (hs n) x),
          mean_norm (h x).integrable (fun ω => NNReal.coe_nonneg _) (h x).mean])
        hbi
      (ae_of_all _ fun x => (h x).L1.comp hl)
    rw [lintegral_zero] at hd
    exact hd.congr (fun n => lintegral_lintegral_swap (f:=R n) (hr n).aemeasurable)
  let E (n : ℕ) (p : ℝ × Ω) := back X T p.1 (s n) p.2 - (profile X ht p.1 p.2 : ℝ)
  have hm (n) : Measurable (E n) := (hA n).sub hU
  have he : Tendsto (fun n => ∫⁻ ω, ∫⁻ x, ‖E n (x,ω)‖ₑ ∂volume ∂P) atTop (𝓝 0) := hlim
  obtain ⟨u,hu,hc⟩ := spatial_subseq hm he
  exact ⟨s ∘ u,fun n => hs _,hl.comp hu.tendsto_atTop,hc⟩
end SHEClosed.Actual
