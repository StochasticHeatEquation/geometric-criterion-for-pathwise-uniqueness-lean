import RectLimit

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable [F.IsComplete P] [F.IsRightContinuous] {μ ν : Measure ℝ}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {t : ℝ≥0}
    {X Y J K : ℝ≥0 → Ω → sites n → ℝ} {B L : ℝ → Ω → sites n → ℝ}
    {φ : State (sites n) → ℝ}

theorem ordered_states (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (a : ∀ T : ℝ, 0 ≤ T → SiteEquation W (μ+ν) T ξ γ X J)
    (b : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ Y K)
    (s : ℝ≥0) (j : sites n) : ∀ᵐ ω ∂P, Y s ω j ≤ X s ω j := by
  have hseed (i : sites n) : seed n μ i ≤ seed n (μ+ν) i := by
    unfold seed
    apply div_le_div_of_nonneg_right _ (by positivity)
    unfold Measure.real
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [Measure.add_apply]
    exact le_add_of_nonneg_right bot_le
  filter_upwards [site_order hn s.coe_nonneg hξ hg hg' (b _ s.coe_nonneg)
    (a _ s.coe_nonneg) hseed] with ω hw
  exact hw _ (by simp) _

omit [F.IsComplete P] [F.IsRightContinuous] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem back_nonneg (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    {s : ℝ≥0} (hs : s ≤ t) {ω : Ω} {i j : sites n} (ho : Y s ω j ≤ X s ω j) :
    0 ≤ back ξ γ X t i j s ω - back ξ γ Y t i j s ω := by
  have h : 0 ≤ semigroup n ((t:ℝ)-s) i j := by
    rw [semigroup,transition]
    exact prob_nonneg (div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hs)) (sq_nonneg _)) _ _ _
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((whiteModel hn hξ hg hg').mono ho) (by positivity)) h)

omit [F.IsComplete P] [F.IsRightContinuous] [IsFiniteMeasure μ] [IsFiniteMeasure ν] in
theorem back_diff_read (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (hx : CellLaw W (μ+ν) t ξ γ X B) (hy : CellLaw W μ t ξ γ Y L) (i j : sites n) :
    Reads W (fun ω => sourceRead B t i j ω - sourceRead L t i j ω)
      (band (spatial (whiteModel hn hξ hg hg') j) t
        (fun s ω => back ξ γ X t i j s ω - back ξ γ Y t i j s ω)) := by
  refine reads_congr (reads_sub (law_band hn hξ hg hg' hx (t := t) le_rfl i j)
    (law_band hn hξ hg hg' hy (t := t) le_rfl i j)) EventuallyEq.rfl ?_
  exact ae_of_all _ fun z => by
    simp only [band,before,indicator]
    split_ifs <;> simp

theorem source_down (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (a : ∀ T : ℝ, 0 ≤ T → SiteEquation W (μ+ν) T ξ γ X J)
    (b : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ Y K)
    (hx : CellLaw W (μ+ν) t ξ γ X B) (hy : CellLaw W μ t ξ γ Y L) (i j : sites n)
    (hf : Measurable φ) (hd : Antitone φ) {C : ℝ} (hc : ∀ y, ‖φ y‖ ≤ C) :
    DownRead P (fun ω => φ (Y t ω)) (fun ω => sourceRead B t i j ω - sourceRead L t i j ω) := by
  let H := fun s ω => back ξ γ X t i j s ω - back ξ γ Y t i j s ω
  have mh : MomentPath P t H := (back_moment hξ hg hg' (site_moment hx (t := t) le_rfl j)).sub
    (back_moment hξ hg hg' (site_moment hy (t := t) le_rfl j))
  have ad : Adapted F H := fun s => (back_ad ξ γ ((a _ t.coe_nonneg).adapted j) s).sub
    (back_ad ξ γ ((b _ t.coe_nonneg).adapted j) s)
  have cy := white_cell hn hξ hg hg' b
  have mr : MemLp (fun ω => φ (Y t ω)) 2 P :=
    MemLp.of_bound (hf.comp (cell_measurable _ _ cy t)).aestronglyMeasurable C
      (ae_of_all _ fun ω => hc _)
  refine mesh_down mr mh ad (back_diff_read hn hξ hg hg' hx hy i j) ?_
  intro s u hsu hu
  have hs := hsu.le.trans hu
  have ha : Measurable[aug P (W.rawFiltration s)] (H s) := by
    have ma := (site_record hn hξ hg hg' a s j).augmented (cellRecord_raw W _ s)
    have mb := (site_record hn hξ hg hg' b s j).augmented (cellRecord_raw W _ s)
    let : MeasurableSpace Ω := aug P (W.rawFiltration s)
    have ms : Measurable (sigma0 ξ γ) := by unfold sigma0; fun_prop
    exact (measurable_const.mul (measurable_const.mul (ms.comp ma))).sub
      (measurable_const.mul (measurable_const.mul (ms.comp mb)))
  have h₀ : 0 ≤ seed n μ := fun i => div_nonneg measureReal_nonneg (by positivity)
  exact white_step_down h₀ cy j hsu hu ha
    ((ordered_states hn hξ hg hg' a b s j).mono fun _ e => back_nonneg hn hξ hg hg' hs e)
    (ad s) (mh.mem hs) hf hd hc

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.source_down
#print axioms Unified.Theory12.DC30.source_down
