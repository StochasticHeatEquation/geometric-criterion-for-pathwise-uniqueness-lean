import CellFullFlow

/-! The stable rectangle increment is constructed on the given PRM.
The estimate also holds for any compensated version, by cell_noise_sign_prm. -/
noncomputable section
open Set Filter MeasureTheory Topology
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory11 SHEClosed.Actual.Tight
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {S : Finset ℤ} {α : Index}
    (M : Model S) (i : S) (N : MarkedPRM α P F) (a b : ℝ≥0)

theorem increment_exists :
    ∃ I, Compensated N (Unified.Local16.driver (fun _ => amplitude M i a b)) I := by
  have hm : Measurable (Function.uncurry (amplitude M i a b)) :=
    measurable_const.indicator (measurableSet_Ioc.prod measurableSet_Ico)
  have hp : MarkedPredictable F (Unified.Local16.driver (fun _ => amplitude M i a b)) := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    exact (hm.comp (((pred_time F).comp measurable_fst).prodMk measurable_snd.fst)).mul
      (measurable_snd.snd.max measurable_const)
  have hc : LocalCost α P (Unified.Local16.driver (fun _ => amplitude M i a b)) := by
    apply (localCost_iff_amplitude (H:=fun _ : Ω => amplitude M i a b) α
      (fun ω => hp.measurable.comp ((measurable_const (a:=ω)).prodMk measurable_id))).mpr
    intro T
    refine ae_of_all _ fun _ => ?_
    have hv : volume (zone M i) < ∞ := measure_Ico_lt_top
    have hz : 0 < α.val := lt_trans zero_lt_one α.property.1
    have hy (s : ℝ≥0) : (∫⁻ y : ℝ, ‖amplitude M i a b s y‖ₑ ^ α.val) ≤ volume (zone M i) := by
      calc
        _ ≤ ∫⁻ y : ℝ, (zone M i).indicator (fun _ => (1:ℝ≥0∞)) y := by
          apply lintegral_mono
          intro y
          by_cases h : y ∈ zone M i <;> by_cases ht : s ∈ Ioc a b <;>
            simp [amplitude,h,ht,ENNReal.zero_rpow_of_pos hz]
        _ = _ := by rw [lintegral_indicator (show MeasurableSet (zone M i) from measurableSet_Ico)]
                    simp
    refine lt_of_le_of_lt (lintegral_mono hy) ?_
    change (∫⁻ _ in Ioc 0 T, volume (zone M i) ∂clock) < ∞
    rw [setLIntegral_const,clock_Ioc (show (0:ℝ≥0) ≤ T from bot_le)]
    exact ENNReal.mul_lt_top hv ENNReal.ofReal_lt_top
  obtain ⟨I,hI,_⟩ := (N.exists_compensated_iff hp).mpr hc
  exact ⟨I,hI⟩

def increment := (increment_exists M i N a b).choose

theorem increment_spec : Compensated N (Unified.Local16.driver (fun _ => amplitude M i a b))
    (increment M i N a b) := (increment_exists M i N a b).choose_spec

theorem cell_noise_sign_jump {a b v : ℝ≥0} (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    (hd : Measurable[aug P (MeasurableSpace.comap (oldMarks a ∘ N.N) inferInstance)] D)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ y, ‖Ψ y‖ ≤ K)
    {x₀ : State S} (_hp : 0 ≤ x₀) {X : Ω → Unified.Theory11.Path S}
    (hx : Forever M N (fun _ => 0) (fun _ => x₀) X) :
    (∫ ω, D ω * increment M i N a b b ω * Ψ (X ω v) ∂P) ≤ 0 :=
  cell_noise_sign_prm M x₀ N i hab hbv hc hD hd hΨ hdec hb (increment_spec M i N a b) hx

end DotCM.Cells
#check @DotCM.Cells.cell_noise_sign_jump
#print axioms DotCM.Cells.increment_spec
#print axioms DotCM.Cells.cell_noise_sign_jump
