import TriHeatNoise

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open scoped InnerProductSpace

omit [F.IsRightContinuous] [F.IsComplete P] in
/-- The scalar heat mean is recovered by testing the full-plane Hilbert variable
on all finite-measure subsets of the time strip. No point evaluation on L². -/
theorem mean_of_center (hv : Paths.PredictableField F.predictable v)
    (he : StripEq P T ν v N) (hn : Integrable (N T) P) (hz : (∫ ω, N T ω ∂P) = 0) :
    Mean P T ν v := by
  have hi : Integrable (U T ν N) P := (integrable_const (Conv.init T ν)).add hn
  have hz' : (∫ ω, U T ν N ω ∂P) = Conv.init T ν := by
    rw [show U T ν N = fun ω => Conv.init T ν + N T ω from rfl,
      integral_add (integrable_const _) hn,hz,integral_const,probReal_univ,one_smul,add_zero]
  let : SigmaFinite (Clock.spaceTime T) := by rw [ClockRoot.strip_eq]; infer_instance
  have hm := read_meas hv
  have hm' : (fun z => ∫⁻ ω, ClockRoot.read v ω z ∂P) =ᵐ[Clock.spaceTime T] heat ν := by
    refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite hm.lintegral_prod_left
      (heat_meas ν) ?_
    intro S hS hfin
    have hK : MeasurableSet (ClockRoot.strip T) := measurableSet_Ioo.prod MeasurableSet.univ
    rw [ClockRoot.strip_eq,Measure.restrict_apply hS] at hfin
    let x : Conv.Space := indicatorConstLp 2 (hS.inter hK) hfin.ne (1:ℝ)
    have test (y : Conv.Space) :
        ⟪x,y⟫_ℝ = ∫ z in S, (y z : ℝ) ∂Clock.spaceTime T := by
      rw [ClockRoot.strip_eq,Measure.restrict_restrict hS]
      exact L2.inner_indicatorConstLp_one _ _ _
    have hf : Clock.spaceTime T S ≠ ∞ := by
      rw [ClockRoot.strip_eq,Measure.restrict_apply hS]
      exact hfin.ne
    let : IsFiniteMeasure ((Clock.spaceTime T).restrict S) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact hf.lt_top⟩
    have hY (y : Conv.Space) : IntegrableOn (fun z => y z) S (Clock.spaceTime T) :=
      ((Lp.memLp y).mono_measure (Measure.restrict_le_self.trans (le_plane T))).integrable
        (by norm_num)
    have hy : ∀ᵐ ω ∂P, (∫⁻ z in S, ClockRoot.read v ω z ∂Clock.spaceTime T) =
        ENNReal.ofReal ⟪x,U T ν N ω⟫_ℝ ∧ 0 ≤ ⟪x,U T ν N ω⟫_ℝ := by
      filter_upwards [he] with ω hw
      have hwe : realField v ω =ᵐ[(Clock.spaceTime T).restrict S] ⇑(U T ν N ω) := ae_restrict_of_ae (s:=S) hw
      have hvi := (hY (U T ν N ω)).congr hwe.symm
      rw [test,integral_congr_ae hwe.symm]
      refine ⟨?_,integral_nonneg (fun _ => NNReal.coe_nonneg _)⟩
      rw [ofReal_integral_eq_lintegral_ofReal hvi (ae_of_all _ (fun _ => NNReal.coe_nonneg _))]
      simp only [realField,ENNReal.ofReal_coe_nnreal,ClockRoot.read]
    rw [← lintegral_lintegral_swap (μ:=P) (ν:=(Clock.spaceTime T).restrict S)
      (f:=ClockRoot.read v) hm.aemeasurable,
      lintegral_congr_ae (hy.mono (fun _ h => h.1)),
      ← ofReal_integral_eq_lintegral_ofReal (hi.const_inner x) (hy.mono (fun _ h => h.2)),
      integral_inner hi,hz',test]
    have e := ae_restrict_of_ae (s:=S) (Conv.init_ae T ν)
    rw [integral_congr_ae e,ofReal_integral_eq_lintegral_ofReal
      ((hY (Conv.init T ν)).congr e) (ae_of_all _ (fun z => HeatStart.nonneg _ _ _))]
    rfl
  filter_upwards [hm'] with z hz
  have hme : Measurable (fun ω => ClockRoot.read v ω z) :=
    hm.comp (measurable_prodMk_right (y:=z))
  have hf : (∫⁻ ω, ClockRoot.read v ω z ∂P) ≠ ∞ := hz.trans_ne ENNReal.ofReal_ne_top
  have h₁ := integrable_toReal_of_lintegral_ne_top hme.aemeasurable hf
  have h₂ := integral_toReal hme.aemeasurable (ae_lt_top hme hf)
  rw [hz,heat,ENNReal.toReal_ofReal (HeatStart.nonneg _ _ _)] at h₂
  exact ⟨h₁,h₂⟩

theorem stage_mean (hk : 0 < k) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) (mild : MildAt b h k T ν u v N) :
    Mean P T ν v := by
  have hp := pred_amp h k hu hv
  have hbound := (noise_expected (zero_lt_one.trans h.lower) hp P T).trans_lt
    (ENNReal.mul_ne_top (ClockRoot.radius_fin T) (root_finite (P:=P) h hk T u v)).lt_top
  obtain ⟨hn,hz⟩ := driver_center (Conv.integrand_pred hp T 1) mild.stochastic hbound
  exact mean_of_center hv mild.mild hn hz

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem mean_restricted (hv : Paths.PredictableField F.predictable v) (hm : Mean P T ν v)
    (S : Set (ℝ × ℝ)) :
    (∫⁻ ω, ∫⁻ z in S, ClockRoot.read v ω z ∂Clock.spaceTime T ∂P) =
      ∫⁻ z in S, heat ν z ∂Clock.spaceTime T := by
  rw [lintegral_lintegral_swap (f:=ClockRoot.read v) (read_meas hv).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hm] with z hz
  rw [heat,← hz.2,ofReal_integral_eq_lintegral_ofReal hz.1
    (ae_of_all _ (fun _ => NNReal.coe_nonneg _))]
  simp only [realField,ClockRoot.read,ENNReal.ofReal_coe_nnreal]

theorem white_lower {W : WhiteNoise P F} (s : Gaussian.WeakSolution W γ μ Z u) :
    SchemePath (.white W) .power γ μ Z u := by
  obtain ⟨p,q⟩ := Original05.white_power_equation s
  exact (⟨s.admissible,p,q⟩ : Series.WhitePath W .power γ μ Z u)

theorem marked_lower {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    (s : Stable.LocalWeakSolution D γ μ Z u) :
    SchemePath (.marked D) .power γ μ Z u := by
  obtain ⟨p,q⟩ := Original05.marked_power_equation s
  exact (⟨s.admissible,p,q⟩ : Series.MarkedPath D .power γ μ Z u)

end SHEUnified.TriHeat
end
