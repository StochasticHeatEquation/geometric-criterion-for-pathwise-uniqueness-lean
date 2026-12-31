import Actual.StripKernel
import SHEClosed.Conditional.Tail
import Unified.TailCountable
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}

theorem norm_lift {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [Countable ι] (e : HilbertBasis ι ℝ E) (Y : Ω → E) {l : ℝ} (hl : 0 < l)
    {B : ℝ≥0∞} (h : ∀ s : Finset ι, P {ω | l^2 < ∑ i ∈ s, ⟪e i,Y ω⟫^2} ≤ B) :
    P {ω | ENNReal.ofReal l < ‖Y ω‖ₑ} ≤ B := by
  let R := fun s : Finset ι => {ω | l^2 < ∑ i ∈ s, ⟪e i,Y ω⟫^2}
  have hm : Monotone R := by
    intro s t hst ω hw
    change l^2 < ∑ i ∈ t, ⟪e i,Y ω⟫^2
    exact lt_of_lt_of_le (show l^2 < ∑ i ∈ s, ⟪e i,Y ω⟫^2 from hw)
      (Finset.sum_le_sum_of_subset_of_nonneg hst (fun _ _ _ => sq_nonneg _))
  have hd : Directed (· ⊆ ·) R := hm.directed_le
  refine (measure_mono (t:=⋃ s, R s) ?_).trans ((hd.measure_iUnion).le.trans (iSup_le h))
  intro ω hw
  have ha : l < ‖Y ω‖ := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg hl.le).mp
    (by simpa only [ofReal_norm] using (show ENNReal.ofReal l < ‖Y ω‖ₑ from hw))
  have hh : Tendsto (fun u : Finset ι => ∑ i ∈ u, ⟪e i,Y ω⟫^2) atTop (𝓝 (‖Y ω‖^2)) := by
    change HasSum (fun i => ⟪e i,Y ω⟫^2) (‖Y ω‖^2)
    simpa only [HasSum,Real.norm_eq_abs,sq_abs] using e.hasSum_norm_inner_sq (Y ω)
  exact mem_iUnion.mpr (hh.eventually (lt_mem_nhds (pow_lt_pow_left₀ ha hl.le (by norm_num : (2:ℕ) ≠ 0)))).exists

def tailK (C : ℝ≥0∞) := 1600 * max 1 C
theorem tailK_fin {C : ℝ≥0∞} (hc : C ≠ ∞) : tailK C ≠ ∞ :=
  ENNReal.mul_ne_top (by norm_num) (max_lt ENNReal.one_lt_top hc.lt_top).ne

variable {ι : Type*} [Fintype ι] [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM δ P F} {C : ℝ≥0∞} {R : ℝ≥0}

theorem array_tail {g : ι → Ω × Point → ℝ} {I : ι → ℝ≥0 → Ω → ℝ}
    (hi : ∀ i, Compensated D (g i) (I i))
    (hz : ∀ i (z : Ω × Point), z.2.1 ≤ 0 → g i z = 0)
    (ht : ∀ i (z : Ω × Point), R < z.2.1 → g i z = 0)
    (hc : C ≠ ∞) (A : Ω → ℝ≥0∞) (M : ℝ≥0) {l : ℝ} (hl : 0 < l)
    (hcst : ∀ ω, spent δ (fun z => Real.sqrt (∑ i, g i z ^ 2) / l) ω R ≤ C * A ω) :
    P {ω | l^2 < ∑ i, I i M ω ^ 2} ≤ tailK C * ∫⁻ ω, min 1 (A ω) ∂P := by
  have hb := tail_proj_sum hi (G:=univ) MeasurableSet.univ hz M (half_pos hl)
  have hsub : {ω | l^2 < ∑ i, I i M ω ^ 2} ⊆
      univ ∩ {ω | ∃ s ≤ M, l^2 < ∑ i, I i s ω ^ 2} := by
    intro ω hw
    exact ⟨mem_univ ω,M,le_rfl,hw⟩
  refine (measure_mono hsub).trans
      ((sign_events I M hl).trans ((ENNReal.div_le_iff (by positivity)
        (ENNReal.natCast_ne_top _)).mpr ((mul_le_mul_right hb 16).trans ?_)))
  rw [Measure.restrict_univ]
  let G := fun z => Real.sqrt (∑ i, g i z ^ 2)
  have he : (∫⁻ ω, min 1 (spent δ (fun z => G z / (l/2)) ω M) ∂P) ≤
      (4 * max 1 C) * ∫⁻ ω, min 1 (A ω) ∂P := by
    rw [← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (by norm_num)
      (max_lt ENNReal.one_lt_top hc.lt_top).ne)]
    apply lintegral_mono
    intro ω
    dsimp only
    rw [mul_min_of_nonneg _ _ zero_le,mul_one]
    apply le_min
    · exact (min_le_left ..).trans (one_le_mul_of_one_le_of_one_le (by norm_num) (le_max_left ..))
    · rw [mul_assoc]
      have hg (z : Ω × Point) (h : R < z.2.1) : G z = 0 := by simp [G,fun i => ht i z h]
      exact (min_le_right ..).trans ((spent_half δ _ hg M ω l).trans
        (mul_le_mul_right ((hcst ω).trans (mul_le_mul_left (le_max_right ..) _)) _))
  refine (mul_le_mul_right (mul_le_mul_right he _) _).trans_eq ?_
  unfold tailK
  ring
end SHEClosed.Actual.Tight
