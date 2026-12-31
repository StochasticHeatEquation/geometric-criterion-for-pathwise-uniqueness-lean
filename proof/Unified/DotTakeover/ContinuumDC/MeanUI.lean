import Unified.DotTakeover.ContinuumDC.Vitali

/-! A nonnegative family is uniformly integrable if it converges in
probability and its expected values are bounded above by a sequence
converging to the exact expectation of the limit. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {H : ℕ → Ω → ℝ} {K : Ω → ℝ} {B : ℕ → ℝ}

theorem min_mean (hi : ∀ n, Integrable (H n) P) (hk : Integrable K P)
    (hp : ∀ n, 0 ≤ᵐ[P] H n) (ht : TendstoInMeasure P H atTop K) :
    Tendsto (fun n => ∫ ω, min (H n ω) (K ω) ∂P) atTop (𝓝 (∫ ω, K ω ∂P)) := by
  apply tendsto_of_subseq_tendsto
  intro s hs
  obtain ⟨r,_,hr⟩ := (ht.comp hs).exists_seq_tendsto_ae
  refine ⟨r,tendsto_integral_of_dominated_convergence (fun ω => ‖K ω‖)
    (F := fun n ω => min (H (s (r n)) ω) (K ω))
    (fun n => ((hi _).inf hk).1) hk.norm ?_ ?_⟩
  · intro n
    filter_upwards [hp (s (r n))] with ω hω
    rcases le_total (H (s (r n)) ω) (K ω) with h|h
    · rw [min_eq_left h, Real.norm_of_nonneg hω]
      exact h.trans (le_abs_self _)
    · rw [min_eq_right h]
  · filter_upwards [hr] with ω hw
    simpa only [min_self, Function.comp_apply] using hw.min (tendsto_const_nhds (x := K ω))

theorem mean_ui (hi : ∀ n, Integrable (H n) P) (hk : Integrable K P)
    (hp : ∀ n, 0 ≤ᵐ[P] H n) (ht : TendstoInMeasure P H atTop K)
    (hb : ∀ n, (∫ ω, H n ω ∂P) ≤ B n)
    (hl : Tendsto B atTop (𝓝 (∫ ω, K ω ∂P))) :
    UniformIntegrable H 1 P := by
  have hmin := min_mean hi hk hp ht
  have L1 : Tendsto (fun n => ∫ ω, ‖(H n - K) ω‖ ∂P) atTop (𝓝 0) := by
    have hub := (hl.add_const (∫ ω, K ω ∂P)).sub (hmin.const_mul 2)
    rw [show (∫ ω, K ω ∂P) + (∫ ω, K ω ∂P) - 2 * (∫ ω, K ω ∂P) = 0 by ring] at hub
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
      (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => ?_)
    have eq (ω : Ω) : ‖(H n - K) ω‖ = (H n ω + K ω) - 2 * min (H n ω) (K ω) := by
      rw [Pi.sub_apply,Real.norm_eq_abs]
      rcases le_total (H n ω) (K ω) with h|h
      · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
        ring
      · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
        ring
    simp_rw [eq]
    have hmin' : Integrable (fun ω => min (H n ω) (K ω)) P := (hi n).inf hk
    have ha : Integrable (fun ω => H n ω + K ω) P := (hi n).add hk
    rw [integral_sub ha (hmin'.const_mul 2),integral_add (hi n) hk, integral_const_mul]
    exact sub_le_sub (add_le_add (hb n) le_rfl) le_rfl
  constructor
  · apply unifIntegrable_of_tendsto_Lp le_rfl ENNReal.one_ne_top
      (fun n => memLp_one_iff_integrable.mpr (hi n)) (memLp_one_iff_integrable.mpr hk)
    have hL := (ENNReal.continuous_ofReal.tendsto _).comp L1
    rw [ENNReal.ofReal_zero] at hL
    refine hL.congr' (Eventually.of_forall fun n => ?_)
    exact (ofReal_integral_norm_eq_lintegral_eNorm ((hi n).sub hk)).trans
      (eLpNorm_one_eq_lintegral_eNorm ((hi n).sub hk).1).symm
  · obtain ⟨C,hC⟩ := hl.bddAbove_range
    refine lt_of_le_of_lt (iSup_le fun n => ?_) (ENNReal.ofReal_lt_top (r:=C))
    rw [eLpNorm_one_eq_lintegral_eNorm (hi n).1, ← ofReal_integral_norm_eq_lintegral_eNorm (hi n)]
    have e := integral_congr_ae ((hp n).mono fun ω hw => Real.norm_of_nonneg hw)
    rw [e]
    exact ENNReal.ofReal_le_ofReal ((hb n).trans (hC (Set.mem_range_self n)))

end Unified.Theory12.ContinuumDC
