import Unified.RegularWhiteStop

/-! Linearity for the normalized Walsh integrals of bounded deterministic tests. -/
open MeasureTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open Gaussian Mild Shift

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {g : Test} {ξ : Ω → FiniteMeasure ℝ}
    {X : Paths.Process Ω}

theorem white_input (h : WhiteEvolution W γ ξ X u) : WhiteInput W γ u :=
  ⟨h.paths.predictable,le_trans (by norm_num) h.admissible.1,
    fun t => h.global_clock.mono fun _ hw => hw t⟩

theorem good_quotient (hg : Good g) (c : ℝ) : Good (fun p => g p / c) := by
  obtain ⟨hm,B,hB⟩ := hg
  refine ⟨hm.div_const c,B/‖c‖,fun z => ?_⟩
  rw [norm_div]
  exact div_le_div_of_nonneg_right (hB z) (norm_nonneg _)

omit [F.IsComplete P] in
theorem white_part_div (w : WhiteInput W γ u) (hg : Good g) (c : ℝ) (k : ℕ) (T : ℝ≥0) :
    w.part (good_quotient hg c) k T = c⁻¹ • w.part hg k T := by
  unfold WhiteInput.part integralUpTo predictableIntegral
  rw [← map_smul]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp (w.stopMem (good_quotient hg c) k) 0 T).toLp _ =
    c⁻¹ • (timeWindow_memLp (w.stopMem hg k) 0 T).toLp _
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards with p
  rw [Pi.smul_apply,smul_eq_mul,Solution.stopProduct γ u (fun p => g p / c),Solution.stopProduct γ u g]
  ring

theorem white_div (w : WhiteInput W γ u) (hg : Good g) (c : ℝ) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, w.noise T (fun p => g p / c) ω = w.noise T g ω / c := by
  filter_upwards [w.stopCover,ae_all_iff.mpr fun k => w.noise_part hg k T,
    ae_all_iff.mpr fun k => w.noise_part (good_quotient hg c) k T,
    ae_all_iff.mpr fun k => Lp.coeFn_smul c⁻¹ (w.part hg k T)] with ω hw h1 h2 h3
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  rw [h1 k hk.le,h2 k hk.le,white_part_div w hg c,h3 k,Pi.smul_apply,smul_eq_mul]
  ring

end Unified.Regular
#print axioms Unified.Regular.white_div
