import Unified.Theory05.WalshShort

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}


variable [IsProbabilityMeasure P] {Z Y : ℝ≥0 → Ω → ℝ}

/-- Two scalar stochastic exponentials localized together. The density is
not assumed to be a true martingale. -/
def PairLocal (Z Y : ℝ≥0 → Ω → ℝ) (F : Filtration ℝ≥0 m) (P : Measure Ω) : Prop :=
  ∃ τ : ℕ → Ω → WithTop ℝ≥0, IsLocalizingSequence F τ P ∧
    ∀ n, Martingale (stoppedProcess Z (τ n)) F P ∧ Martingale (stoppedProcess Y (τ n)) F P

theorem stopped_mass {τ : Ω → WithTop ℝ≥0}
    (hm : Martingale (stoppedProcess Z τ) F P) (hz : Z 0 = fun _ => 1) (t : ℝ≥0) :
    (∫ ω, stoppedProcess Z τ t ω ∂P) = 1 := by
  have he := hm.setIntegral_eq (show (0:ℝ≥0) ≤ t from bot_le) MeasurableSet.univ
  have h0 : stoppedProcess Z τ 0 = fun _ => 1 := by
    funext ω
    rw [stoppedProcess_eq_of_le (show ((0:ℝ≥0) : WithTop ℝ≥0) ≤ τ ω from bot_le),hz]
  simpa [h0] using he.symm

omit [IsProbabilityMeasure P] in
theorem integrable_limit {f : Ω → ℝ} {g : ℕ → Ω → ℝ}
    (hi : ∀ n, Integrable (g n) P) (hp : ∀ n ω, 0 ≤ g n ω)
    (hm : ∀ n, (∫ ω, g n ω ∂P) = 1)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => g n ω) atTop (𝓝 (f ω))) :
    Integrable f P ∧ (∫ ω, f ω ∂P) ≤ 1 := by
  have hh : (∫⁻ ω, ‖f ω‖ₑ ∂P) ≤ liminf (fun n => ∫⁻ ω, ‖g n ω‖ₑ ∂P) atTop := by
    refine le_trans ?_ (lintegral_liminf_le' (fun n => (hi n).aemeasurable.eNorm))
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [hl] with ω h using h.eNorm.liminf_eq.symm
  have he (n) : (∫⁻ ω, ‖g n ω‖ₑ ∂P) = 1 := by
    simp_rw [Real.eNorm_eq_ofReal (hp n _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (ae_of_all _ (hp n)),hm]
    simp
  simp only [he,liminf_const] at hh
  have h : Integrable f P := ⟨aestronglyMeasurable_of_tendsto_ae _
    (fun n => (hi n).aestronglyMeasurable) hl,hh.trans_lt ENNReal.one_lt_top⟩
  have h0 : 0 ≤ᵐ[P] f := hl.mono fun ω hω => ge_of_tendsto' hω (fun n => hp n ω)
  refine ⟨h,?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (by norm_num : (0:ℝ) ≤ 1)).mp
  rw [ofReal_integral_eq_lintegral_ofReal h h0,ENNReal.ofReal_one]
  exact (lintegral_mono_ae (ae_of_all P (fun ω => ENNReal.ofReal_le_ofReal (le_abs_self (f ω)) :
    ∀ ω, ENNReal.ofReal (f ω) ≤ ENNReal.ofReal |f ω|))).trans (by simpa [Real.eNorm_eq_ofReal_abs] using hh)

#print axioms integrable_limit
end Theory05.Walsh
