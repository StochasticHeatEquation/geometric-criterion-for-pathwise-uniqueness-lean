import Unified.BridgeEquality
import Unified.ClockIto

/-! A random envelope at a restart. All estimates work directly on
finite measures, including the restriction to a null event. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace Set
open scoped NNReal ENNReal

namespace Unified.Local18
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {B : Ω → ℝ}

/-- Only the local martingale needs right continuity. The inequalities
at deterministic cuts do not have to hold on a common full set. -/
theorem right_envelope (rc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω))
    (hb : ∀ t ≤ T, ∀ᵐ ω ∂P, M t ω ≤ B ω) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, M t ω ≤ B ω := by
  have d (n) : ∀ᵐ ω ∂P, M (min (denseSeq ℝ≥0 n) T) ω ≤ B ω := hb _ (min_le_right ..)
  filter_upwards [rc,hb T le_rfl,ae_all_iff.mpr d] with ω hω ht hd t le
  rcases le.eq_or_lt with rfl | lt
  · exact ht
  by_contra! h
  have ht' : ∀ᶠ s in 𝓝[>] t, B ω < M s ω :=
    (hω.isRightContinuous t).eventually (lt_mem_nhds h)
  obtain ⟨u,hu,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp ht'
  obtain ⟨n,hn⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
    (nonempty_Ioo.mpr (lt_min hu lt))
  have hle := hd n
  rw [min_eq_left (lt_min_iff.mp hn.2).2.le] at hle
  exact hle.not_gt (hsub ⟨hn.1,(lt_min_iff.mp hn.2).1⟩)

/-- Random-envelope counterpart of Clock.gap_estimate. The loss is the
integral of the initial charge, with no deterministic mass cap. -/
theorem restart_gap [IsFiniteMeasure P] (hl : Locally (fun Z => Martingale Z F P) F M P)
    (hz : M 0 = 0) (ib : Integrable B P)
    (rc : ∀ᵐ ω ∂P, IsCadlag (fun t => M t ω))
    (hb : ∀ t ≤ T, ∀ᵐ ω ∂P, M t ω ≤ B ω) :
    (∫⁻ ω, ENNReal.ofReal (B ω - M T ω) ∂P) ≤ ENNReal.ofReal (∫ ω, B ω ∂P) := by
  obtain ⟨τ,hτ,hm⟩ := hl
  let Z (n : ℕ) := stoppedProcess (fun i => {ω | ⊥ < τ n ω}.indicator (M i)) (τ n)
  have h₀ (n : ℕ) : Z n 0 = 0 := by
    funext ω
    unfold Z
    rw [stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from bot_le), hz]
    simp
  have dom (n : ℕ) : 0 ≤ᵐ[P] (fun ω => B ω - Z n T ω) := by
    filter_upwards [right_envelope rc hb] with ω hω
    apply sub_nonneg.mpr
    by_cases h : ⊥ < τ n ω
    · have hu : min (T : WithTop ℝ≥0) (τ n ω) ≠ ⊤ :=
        ((min_le_left ..).trans_lt (WithTop.coe_lt_top T)).ne
      unfold Z stoppedProcess
      dsimp only
      rw [indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h)]
      exact hω _ ((WithTop.untopA_le_iff hu).mpr (min_le_left ..))
    unfold Z stoppedProcess
    dsimp only
    rw [indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h)]
    simpa [hz] using hω 0 bot_le
  let G (n : ℕ) (ω : Ω) := ENNReal.ofReal (B ω - Z n T ω)
  have hi (n : ℕ) : Integrable (fun ω => B ω - Z n T ω) P := ib.sub ((hm n).integrable T)
  have hG (n : ℕ) : AEMeasurable (G n) P := (hi n).aemeasurable.ennreal_ofReal
  have he (n : ℕ) : (∫⁻ ω, G n ω ∂P) = ENNReal.ofReal (∫ ω, B ω ∂P) := by
    have e := (hm n).setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
    change (∫ ω in univ, Z n 0 ω ∂P) = ∫ ω in univ, Z n T ω ∂P at e
    rw [setIntegral_univ,setIntegral_univ,h₀] at e
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (dom n),
      integral_sub ib ((hm n).integrable T), ← e]
    simp
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le' (u := atTop) hG).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n => (he n).le).frequently))
  filter_upwards [hτ.tendsto_top] with ω hω
  have hconv : Tendsto (fun n => G n ω) atTop (𝓝 (ENNReal.ofReal (B ω - M T ω))) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n hn
    have hp : ⊥ < τ n ω := bot_le.trans_lt hn
    unfold G Z
    rw [stoppedProcess_eq_of_le hn.le, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hp)]
  exact hconv.liminf_eq.ge

end Unified.Local18
