import Unified.Local16.RegBoundsTerminal

/- Conditional Fatou on B ∩ {s ≤ τ_n}. This step never uses integrability
   of the unrestricted stochastic integral. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set SheTheorem
open scoped NNReal ENNReal
open RegularizedBounds (mass mass_adapted)
namespace Unified.Theory15
namespace MassRead
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
    {I : ℝ≥0 → Ω → ℝ} {τ : ℕ → Ω → WithTop ℝ≥0} {s t : ℝ≥0}

omit [IsProbabilityMeasure P] in
theorem to_locally (hz : I 0 =ᵐ[P] 0) (hτ : IsLocalizingSequence F τ P)
    (hm : ∀ n, Martingale (stoppedProcess I (τ n)) F P) :
    Locally (fun Z => Martingale Z F P) F I P := by
  refine ⟨τ,hτ,fun n => ?_⟩
  rw [stoppedProcess_indicator_comm']
  have hs : MeasurableSet[F 0] {ω | ⊥ < τ n ω} :=
    (hτ.isStoppingTime n).measurableSet_gt (0 : ℝ≥0)
  refine (hm n).congr (fun t => ((hm n).1 t).indicator (F.mono bot_le _ hs)) ?_
  intro t
  filter_upwards [hz] with ω hw
  by_cases ha : ⊥ < τ n ω
  · exact (indicator_of_mem ha _).symm
  · have hb : τ n ω = ⊥ := le_bot_iff.mp (le_of_not_gt ha)
    rw [indicator_of_notMem ha]
    unfold stoppedProcess
    rw [hb,min_eq_right bot_le]
    exact hw

theorem conditional_fatou (he : ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass:ℝ) + I t ω)
    (hτ : IsLocalizingSequence F τ P) (hm : ∀ n, Martingale (stoppedProcess I (τ n)) F P)
    (hst : s ≤ t) {B : Set Ω} (hB : MeasurableSet[F s] B) :
    (∫⁻ ω in B, ENNReal.ofReal (mass X t ω) ∂P) ≤
      ∫⁻ ω in B, ENNReal.ofReal (mass X s ω) ∂P := by
  let L (n : ℕ) (r : ℝ≥0) (ω : Ω) := (μ.mass : ℝ) + stoppedProcess I (τ n) r ω
  have hL (n : ℕ) : Martingale (L n) F P :=
    (martingale_const F P (μ.mass : ℝ)).add (hm n)
  have hn (n : ℕ) (r : ℝ≥0) : 0 ≤ᵐ[P] L n r := by
    filter_upwards [he] with ω hw
    unfold L stoppedProcess
    rw [← hw]
    exact NNReal.coe_nonneg _
  let A (n : ℕ) := B ∩ {ω | (s:WithTop ℝ≥0) ≤ τ n ω}
  have hA (n) : MeasurableSet[F s] (A n) :=
    hB.inter ((hτ.isStoppingTime n).measurableSet_ge s)
  let Y (n : ℕ) := (A n).indicator (fun ω => ENNReal.ofReal (L n t ω))
  have hy (n) : Measurable (Y n) :=
    (((hL n).1 t).measurable.mono (F.le t) le_rfl).ennreal_ofReal.indicator (F.le s _ (hA n))
  have hb (n) : (∫⁻ ω, Y n ω ∂P) ≤ ∫⁻ ω in B, ENNReal.ofReal (mass X s ω) ∂P := by
    unfold Y
    rw [lintegral_indicator (F.le s _ (hA n))]
    rw [← ofReal_integral_eq_lintegral_ofReal ((hL n).integrable t).integrableOn
        (ae_restrict_of_ae (hn n t)),← (hL n).setIntegral_eq hst (hA n),
      ofReal_integral_eq_lintegral_ofReal ((hL n).integrable s).integrableOn
        (ae_restrict_of_ae (hn n s))]
    refine le_trans ?_ (lintegral_mono' (Measure.restrict_mono
      (show A n ⊆ B from inter_subset_left) le_rfl) le_rfl)
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem (F.le s _ (hA n)),ae_restrict_of_ae he] with ω hω hw
    unfold L
    rw [stoppedProcess_eq_of_le hω.2,hw]
  rw [← lintegral_indicator (F.le s _ hB)]
  refine le_trans ?_ ((lintegral_liminf_le (μ:=P) (u:=atTop) hy).trans
    (liminf_le_of_frequently_le (Eventually.of_forall hb).frequently))
  apply lintegral_mono_ae
  filter_upwards [hτ.tendsto_top,he] with ω hω hw
  by_cases ho : ω ∈ B
  · rw [indicator_of_mem ho]
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top t))] with n hn
    have ha : ω ∈ A n := ⟨ho,(WithTop.coe_le_coe.mpr hst).trans hn.le⟩
    unfold Y
    rw [indicator_of_mem ha]
    unfold L
    rw [stoppedProcess_eq_of_le hn.le,hw]
  · rw [indicator_of_notMem ho]
    exact zero_le

theorem super_of_local (ad : Adapted F X) (hz : ∀ᵐ ω ∂P, X 0 ω = μ)
    (he : ∀ᵐ ω ∂P, ∀ t, mass X t ω = (μ.mass:ℝ) + I t ω)
    (hτ : IsLocalizingSequence F τ P) (hm : ∀ n, Martingale (stoppedProcess I (τ n)) F P) :
    Supermartingale (mass X) F P ∧
    ∀ t, (∫⁻ ω, (X t ω : Measure ℝ) univ ∂P) ≤ μ.mass := by
  have hb (t : ℝ≥0) : (∫⁻ ω, ENNReal.ofReal (mass X t ω) ∂P) ≤ μ.mass := by
    have hh := conditional_fatou he hτ hm (show (0:ℝ≥0) ≤ t from bot_le)
      (B:=univ) MeasurableSet.univ
    rw [setLIntegral_univ,setLIntegral_univ] at hh
    refine hh.trans ?_
    have eq : (fun ω => ENNReal.ofReal (mass X 0 ω)) =ᵐ[P] fun _ => (μ.mass:ℝ≥0∞) :=
      hz.mono fun ω h => by simp only [mass,h,ENNReal.ofReal_coe_nnreal]
    rw [lintegral_congr_ae eq,lintegral_const,measure_univ,mul_one]
  have hf (t : ℝ≥0) : Integrable (mass X t) P := by
    refine ⟨((mass_adapted ad t).mono (F.le t)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    simp only [mass,Real.eNorm_of_nonneg (NNReal.coe_nonneg _)]
    exact (hb t).trans_lt ENNReal.coe_lt_top
  have hsub : Submartingale (-mass X) F P := by
    refine submartingale_of_setIntegral_le (fun t => (mass_adapted ad t).neg)
      (fun t => (hf t).neg) ?_
    intro s t hst B hB
    simp only [Pi.neg_apply,integral_neg,neg_le_neg_iff]
    have hpos : 0 ≤ ∫ ω in B, mass X s ω ∂P := integral_nonneg (fun ω => NNReal.coe_nonneg _)
    apply (ENNReal.ofReal_le_ofReal_iff hpos).mp
    rw [ofReal_integral_eq_lintegral_ofReal (hf t).integrableOn
        (ae_of_all _ fun _ => NNReal.coe_nonneg _),
      ofReal_integral_eq_lintegral_ofReal (hf s).integrableOn
        (ae_of_all _ fun _ => NNReal.coe_nonneg _)]
    exact conditional_fatou he hτ hm hst hB
  exact ⟨by simpa using hsub.neg,fun t => by
    simpa only [mass,ENNReal.ofReal_coe_nnreal,FiniteMeasure.ennreal_mass] using hb t⟩

end MassRead
end Unified.Theory15
