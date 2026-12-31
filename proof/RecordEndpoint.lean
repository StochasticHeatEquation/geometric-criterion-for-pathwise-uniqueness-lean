import RecordContraction

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

variable {μ : Measure ℝ} {X J : ℝ≥0 → Ω → sites n → ℝ} {T : ℝ}
    {t : ℝ≥0} {B : ℝ × Ω × ℝ → ℝ} {C : ℕ → ℝ × Ω × ℝ → ℝ}

def focus (t : ℝ≥0) (i j : sites n) (B : ℝ × Ω × ℝ → ℝ) (z : ℝ × Ω × ℝ) :=
  semigroup n (t-z.1) i j * before t z.1 (tileIn j B z)

theorem focus_limit (t : ℝ≥0) (i j : sites n)
    (hb : MemLp B 2 (planeNoise P)) (hc : ∀ k, MemLp (C k) 2 (planeNoise P))
    (hl : Tendsto (fun k => ∫ z, (C k z - B z)^2 ∂planeNoise P) atTop (𝓝 0))
    (hi : MemLp (focus t i j B) 2 (planeNoise P))
    (hi' : ∀ k, MemLp (focus t i j (C k)) 2 (planeNoise P)) :
    Tendsto (fun k => ∫ z, (focus t i j (C k) z - focus t i j B z)^2 ∂planeNoise P)
      atTop (𝓝 0) := by
  obtain ⟨L,hL⟩ := (isCompact_Icc (a := (0:ℝ)) (b := t)).exists_bound_of_continuousOn
    (entry_cont i j).continuousOn
  have hh := hl.const_mul ((L / (1/(n:ℝ)))^2)
  rw [mul_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun k => integral_nonneg (fun _ => sq_nonneg _)) (fun k => ?_)
  rw [← integral_const_mul]
  refine integral_mono (((hi' k).sub hi).integrable_sq)
    (((hc k).sub hb).integrable_sq.const_mul _) ?_
  intro z
  by_cases hs : z.1 ∈ Ico (0:ℝ) t
  · by_cases hy : z.2.2 ∈ tile n j.val
    · simp only [focus,before,tileIn,ite_eq_left hs,indicator_of_mem hy]
      rw [← mul_sub,← sub_div,mul_pow]
      have he := hL ((t:ℝ)-z.1) ⟨sub_nonneg.mpr hs.2.le,sub_le_self _ hs.1⟩
      rw [Real.norm_eq_abs] at he
      refine (mul_le_mul_of_nonneg_right (sq_le_sq.mpr (he.trans (le_abs_self L))) (sq_nonneg _)).trans_eq ?_
      ring
    · simp only [focus,before,tileIn,ite_eq_left hs,indicator_of_notMem hy,mul_zero,sub_zero,zero_pow (by norm_num : 2 ≠ 0)]
      positivity
  · simp only [focus,before,ite_eq_right hs,mul_zero,sub_zero,zero_pow (by norm_num : 2 ≠ 0)]
    positivity

theorem endpoint_limit (t : ℝ≥0) (i j : sites n)
    (hb : MemLp B 2 (planeNoise P)) (hc : ∀ k, MemLp (C k) 2 (planeNoise P))
    (hl : Tendsto (fun k => ∫ z, (C k z - B z)^2 ∂planeNoise P) atTop (𝓝 0))
    {Z : Ω → ℝ} {Y : ℕ → Ω → ℝ} (hr : Reads W Z (focus t i j B))
    (hr' : ∀ k, Reads W (Y k) (focus t i j (C k))) : TendstoInMeasure P Y atTop Z := by
  have h := focus_limit t i j hb hc hl (reads_L2 hr) (fun k => reads_L2 (hr' k))
  refine reads_limit (W := W) (c := fun _ => 0) (d := 0) tendsto_const_nhds ?_ ?_ h
  · simpa only [sub_zero] using hr'
  · simpa only [sub_zero] using hr

variable [F.IsRightContinuous] [F.IsComplete P] [IsFiniteMeasure μ]

theorem fixed_record (hn : 0 < n) (ht : 0 < T) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (d : AllDriven W μ (burn T ξ γ (cellField X)) X J)
    (a : MemLp (frame T (cellField X)) 2 (planeNoise P)) (hs : (t:ℝ) ≤ T) (i : sites n) :
    Recorded P (cellRecord W (whiteModel hn hξ hg hg') t) (fun ω => X t ω i) := by
  obtain ⟨Y,p,hl⟩ := field_approx hn ht hξ hg hg' d a
  choose Z K e using fun k => next_exists μ hn hξ hg hg' (p k)
  have mb := burn_meas T ξ γ (d.toDriven.predict hn)
  refine recorded_state d mb i (fun j => ?_)
  have hr := driven_source d mb t i j
  have hr' (k) := driven_source (e k) (burn_meas T ξ γ (p k).pred) t i j
  have hc := endpoint_limit (W := W) t i j (burn_L2 hξ hg hg' a)
    (fun k => burn_L2 hξ hg hg' (p k).mem) hl hr hr'
  exact recorded_limit (fun k => layer_source hn hξ hg hg' (p k) (e k) hs i j) hc

theorem site_record (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J) (t : ℝ≥0) (i : sites n) :
    Recorded P (cellRecord W (whiteModel hn hξ hg hg') t) (fun ω => X t ω i) := by
  have hp : (0 : ℝ) < t + 1 := by positivity
  have hle : (t:ℝ) ≤ t + 1 := le_add_of_nonneg_right zero_le_one
  obtain ⟨Y,L,K,hy,d,_⟩ := local_realization W μ hn hp hξ hg hg'
  have ha := (given_reads hn hp.le hξ hg hg' hy).1
  refine (fixed_record hn hp hξ hg hg' d ha hle i).eq ?_
  filter_upwards [site_pathwise_unique hn hp.le hξ hg hg' (h _ hp.le) hy] with ω hw
  exact congrFun (hw t (by simpa using Real.toNNReal_mono hle)) i

theorem white_cell (hn : 0 < n) (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : ∀ T : ℝ, 0 ≤ T → SiteEquation W μ T ξ γ X J) :
    cellEquation (.white W) (whiteModel hn hξ hg hg') (seed n μ) X :=
  gaussian_cell_equation hn hξ hg hg' h fun i t =>
    (site_record hn hξ hg hg' h t i).augmented (cellRecord_raw W _ t)

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.focus_limit
#print axioms Unified.Theory12.DC30.focus_limit
#check Unified.Theory12.DC30.fixed_record
#print axioms Unified.Theory12.DC30.fixed_record
#check Unified.Theory12.DC30.site_record
#print axioms Unified.Theory12.DC30.site_record
#check Unified.Theory12.DC30.white_cell
#print axioms Unified.Theory12.DC30.white_cell
