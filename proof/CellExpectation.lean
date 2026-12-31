import CellSign

/-! The signed payoff is integrable on both branches. This makes the
expectation estimate explicit, including the unbounded rectangle score. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory11 SHEClosed.Actual.Tight SHEUnified.R4
namespace DotCM.Cells
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {S : Finset ℤ} {α : ℝ}

theorem rectangle_integrable (d : CellDriver P F α) (M : Model S) (i : S) (a b : ℝ≥0) :
    Integrable (rectangleNoise d M i a b) P := by
  cases d with
  | white W =>
    obtain ⟨v,_,hv⟩ := W.marginal (cell M i a b)
    have hm : MeasurePreserving (W.value (cell M i a b)) P (gaussianReal 0 v) :=
      ⟨W.measurable _,hv⟩
    have hi : Integrable (fun x : ℝ => x) (gaussianReal 0 v) :=
      memLp_one_iff_integrable.mp (memLp_id_gaussianReal' 1 (by norm_num))
    rw [← hm.map_eq] at hi
    have h := (integrable_map_measure measurable_id.aestronglyMeasurable
      hm.measurable.aemeasurable).mp hi
    exact h.const_mul (Real.sqrt 2)
  | @marked δ N =>
    let H := fun _ : Ω => amplitude M i a b
    let I := increment M i N a b
    have hi : Compensated N (Unified.Local16.driver H) I := increment_spec M i N a b
    have hc : (∫⁻ ω, amplitudeClock δ H 0 b ω ^ (1/δ.val) ∂P) < ∞ := by
      obtain ⟨w,hw⟩ := ((localCost_iff_amplitude (H:=H) δ
        (fun ω => hi.predictable.measurable.comp ((measurable_const (a:=ω)).prodMk measurable_id))).mp
          hi.localCost b).exists
      change (∫⁻ _ : Ω, amplitudeClock δ H 0 b w ^ (1/δ.val) ∂P) < ∞
      rw [lintegral_const,measure_univ,mul_one]
      exact ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one (zero_le_one.trans δ.property.1.le)) hw.ne
    let u := trunc (exhaustion δ) Nat.cast (Unified.Local16.driver H)
    have hu : Unified.Stable.Approx δ F (Unified.Local16.driver H) u := canonical hi.predictable δ
    obtain ⟨n,hn⟩ := ((Unified.Local16.canonical_l1 hi b hc).eventually
      (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have hj : Integrable (N.value (u n) b) P := Laplace.value_int N (hu.finite n) b
    have he : Integrable (N.value (u n) b - I b) P :=
      ⟨hj.1.sub (((Unified.Local16.driver_adapted hi b).mono (F.le b) le_rfl).aestronglyMeasurable),hn⟩
    change Integrable (I b) P
    simpa only [sub_sub_cancel] using hj.sub he

omit [F.IsRightContinuous] in
theorem drivingPast_le (d : CellDriver P F α) (a : ℝ≥0) : drivingPast d a ≤ m := by
  have : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  cases d with
  | white W => exact aug_le (W.rawFiltration.le a)
  | marked N =>
    have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
    exact aug_le ((measurable_oldMarks a).comp hn).comap_le

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem cell_measurable (d : CellDriver P F α) (M : Model S) {x₀ : State S}
    {Y : ℝ≥0 → Ω → State S} (hy : cellEquation d M x₀ Y) (v : ℝ≥0) : Measurable (Y v) := by
  cases d with
  | white W =>
    obtain ⟨_,_,hu⟩ := hy
    exact Measurable.of_eval (fun j => (hu.adapted j v).mono (F.le v) le_rfl)
  | marked N =>
    change Forever M N (fun _ => 0) (fun _ => x₀) (fun ω t => Y t ω) at hy
    exact ((hy v).adapted v).mono (F.le v) le_rfl

theorem cell_noise_sign_expectation (d : CellDriver P F α) (M : Model S) (i : S)
    {a b v : ℝ≥0} (hab : a < b) (hbv : b ≤ v)
    {D : Ω → ℝ} {C : ℝ} (hc : 0 ≤ C) (hD : ∀ᵐ ω ∂P, D ω ∈ Icc 0 C)
    (hd : Measurable[drivingPast d a] D)
    {Ψ : State S → ℝ} (hΨ : Measurable Ψ) (hdec : Antitone Ψ) {K : ℝ} (hb : ∀ y, ‖Ψ y‖ ≤ K)
    {x₀ : State S} (hp : 0 ≤ x₀)
    {Y : ℝ≥0 → Ω → State S} (hy : cellEquation d M x₀ Y) :
    Integrable (fun ω => D ω * rectangleNoise d M i a b ω * Ψ (Y v ω)) P ∧
    (∫ ω, D ω * rectangleNoise d M i a b ω * Ψ (Y v ω) ∂P) ≤ 0 := by
  refine ⟨?_,cell_noise_sign d M i hab hbv hc hD hd hΨ hdec hb hp hy⟩
  have hB : ∀ᵐ ω ∂P, ‖D ω‖ ≤ C := by
    filter_upwards [hD] with ω h
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have hi := (rectangle_integrable d M i a b).mul_bdd
    (hd.mono (drivingPast_le d a) le_rfl).aestronglyMeasurable hB
  have hm := hΨ.comp (cell_measurable d M hy v)
  have h := hi.mul_bdd hm.aestronglyMeasurable (ae_of_all _ fun ω => hb (Y v ω))
  refine h.congr (ae_of_all _ fun ω => ?_)
  simp only [Function.comp_apply]
  ring

end DotCM.Cells
#check @DotCM.Cells.cell_noise_sign_expectation
#print axioms DotCM.Cells.rectangle_integrable
#print axioms DotCM.Cells.cell_noise_sign_expectation
