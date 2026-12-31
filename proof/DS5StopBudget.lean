import DS5ExitTest

/-! Close the localized integral on the positive cut. Only the fixed
    integrable terminal mass is used to pass to the limit. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Stable SheTheorem
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Cut
set_option maxHeartbeats 2200000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ}
    {p : Trial P F q H a K A h}

variable [F.IsComplete P] [F.IsRightContinuous]

theorem budget_of_right (hrc : PairRight p) : CutBudget p := by
  let top : Icc p.t (2:ℝ≥0) := ⟨2,p.time,le_rfl⟩
  let bot : Icc p.t (2:ℝ≥0) := ⟨p.t,le_rfl,p.time⟩
  obtain ⟨τ,_,ht,hl,he,hz⟩ := p.loc 2 top.property
  let Z := fun n => stoppedProcess (p.X 2) (τ n)
  let B := fun n => {w | τ n w < ((2:ℝ≥0) : WithTop ℝ≥0)}
  have mb (n) : MeasurableSet (B n) := F.le 2 _ ((ht n).measurableSet_lt 2)
  have mc := F.le p.t _ p.mc
  have im : Integrable (p.M 2) P := p.mart.integrable top
  have ix : Integrable (p.X 2 2) P := (integrable_at_end p).congr (p.endpoint 2 top.property).symm
  have bound (n) : (∫ w in p.cut, p.X 2 p.t w ∂P) ≤ (∫ w in p.cut, p.mass 2 w ∂P) +
      2 * ∫ w in B n, p.M 2 w ∂P := by
    have iz : Integrable (Z n 2) P := (hz n).integrable top
    have start : Z n p.t = p.X 2 p.t := by
      funext w
      simp only [Z,stoppedProcess]
      rw [min_eq_left (hl n w), WithTop.untopA_eq_untop (WithTop.coe_lt_top p.t).ne]
      rfl
    have eq : (∫ w in p.cut, Z n p.t w ∂P) = ∫ w in p.cut, Z n 2 w ∂P :=
      (hz n).setIntegral_eq (i:=bot) (j:=top) (show bot ≤ top from p.time) p.mc
    rw [start] at eq
    rw [eq,← integral_congr_ae (ae_restrict_of_ae (p.endpoint 2 top.property))]
    refine le_trans ?_ (add_le_add le_rfl (exit_test hrc (ht n) (hl n) (hz n)))
    rw [← integral_indicator mc,← integral_indicator mc,← integral_indicator (mb n),
      ← integral_add (ix.indicator mc) (iz.indicator (mb n))]
    refine integral_mono_ae (iz.indicator mc) ((ix.indicator mc).add (iz.indicator (mb n))) ?_
    filter_upwards [p.xn 2 top.property] with w hn
    have xpos := hn 2 top.property
    by_cases hb : w ∈ B n
    · have zpos : 0 ≤ Z n 2 w := by
        have ht₂ : τ n w < ((2:ℝ≥0) : WithTop ℝ≥0) := hb
        have nz : τ n w ≠ ⊤ := (ht₂.trans (WithTop.coe_lt_top _)).ne
        simp only [Z,stoppedProcess,min_eq_right ht₂.le]
        exact hn _ ⟨(WithTop.le_untopA_iff nz).mpr (hl n w),
          (WithTop.untopA_le_iff nz).mpr ht₂.le⟩
      by_cases h : w ∈ p.cut <;> simp [hb,h,xpos,zpos]
    · have last : ((2:ℝ≥0) : WithTop ℝ≥0) ≤ τ n w := le_of_not_gt hb
      have zw : Z n 2 w = p.X 2 2 w := by
        simp only [Z,stoppedProcess]
        rw [min_eq_left last, WithTop.untopA_eq_untop (WithTop.coe_lt_top (2:ℝ≥0)).ne]
        rfl
      by_cases h : w ∈ p.cut <;> simp [hb,h,zw]
  have lim : Tendsto (fun n => ∫ w in B n, p.M 2 w ∂P) atTop (𝓝 0) := by
    simp_rw [← integral_indicator (mb _)]
    have ha : Tendsto (fun n => ∫ w, (B n).indicator (p.M 2) w ∂P) atTop
        (𝓝 (∫ _ : Ω, (0:ℝ) ∂P)) := by
      refine tendsto_integral_of_dominated_convergence (fun w => ‖p.M 2 w‖)
        (fun n => (im.indicator (mb n)).aestronglyMeasurable) im.norm ?_ ?_
      · intro n
        exact ae_of_all _ fun w => norm_indicator_le_norm_self _ _
      · filter_upwards [he] with w hw
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hw] with n hn
        exact (indicator_of_notMem (show w ∉ B n from not_lt.mpr hn) (p.M 2)).symm
    simpa using ha
  unfold CutBudget
  have h := ge_of_tendsto' ((lim.const_mul 2).const_add (∫ w in p.cut, p.mass 2 w ∂P)) bound
  simpa using h

#print axioms budget_of_right
end DS5.Cut
