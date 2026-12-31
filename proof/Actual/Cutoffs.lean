import Actual.Uniform

open MeasureTheory Set Unified Unified.Mild Unified.Stable SHEClosed.Joint SHEClosed.Conditional Filter
open scoped NNReal ENNReal Topology CompactlySupported BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {u : Paths.Field Ω} {a : ℝ}
    {H : ℝ≥0 → Test → Ω → ℝ}

def UniformProb (P : Measure Ω) (Y : ℕ → Ω → ℝ≥0 → ℝ) (M : Ω → ℝ≥0 → ℝ) :=
  ∀ (T : ℝ≥0) (ε : ℝ), 0 < ε → Tendsto
    (fun n => P {ω | ∃ t ≤ T, ε ≤ dist (Y n ω t) (M ω t)}) atTop (𝓝 0)

def spatialCut (n : ℕ) : Test := flat (cutoff n).toBoundedContinuousFunction

theorem good_cut (n : ℕ) : Good (spatialCut n) := flat_good _
theorem cut_bound (n : ℕ) (z : ℝ≥0 × ℝ) : ‖spatialCut n z‖ ≤ 1 := (cutoff_spec.2.1 n z.2).2
theorem cut_limit (z : ℝ≥0 × ℝ) : Tendsto (fun n => spatialCut n z) atTop (𝓝 (flat 1 z)) :=
  cutoff_spec.2.2.1 z.2

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem stable_ucp {α : Index} {D : MarkedPRM α P F}
    (hi : ∀ g, Good g → Compensated D (timeMarkField 1 u g) (fun t => H t g))
    (T : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |H t (spatialCut n) ω - H t (flat 1) ω|})
      atTop (𝓝 0) := by
  have h1 := hi _ (flat_good 1)
  have hd (n) := (hi _ (good_cut n)).sub h1
  apply IsIntegral.dominated_zero (J:=fun n t => H t (spatialCut n) - H t (flat 1))
    (v:=fun n => timeMarkField 1 u (spatialCut n) - timeMarkField 1 u (flat 1))
    (D:=D) (fun n => (hd n).isIntegral) h1.localCost (fun n => (hd n).predictable) _ _ T ε he
  · intro n z
    apply cost_diff _ le_rfl
    simp only [timeMarkField,abs_mul]
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
    simpa [flat,Real.norm_eq_abs] using cut_bound n (z.2.1,z.2.2.1)
  · intro z
    apply tendsto_sub_nhds_zero_iff.mpr
    exact ((cut_limit (z.2.1,z.2.2.1)).mul tendsto_const_nhds).mul tendsto_const_nhds

theorem realized_cutoffs (h : Realized P F a u H) (T : ℝ≥0) {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P {ω | ∃ t ≤ T, ε < |H t (spatialCut n) ω - H t (flat 1) ω|})
      atTop (𝓝 0) := by
  rcases h with ⟨_,W,h,rfl⟩|⟨α,D,_,hi⟩
  · exact white_ucp h good_cut cut_bound (flat_good 1) cut_limit T he
  · exact stable_ucp (D:=D) (u:=u) (fun g hg => (hi g hg).1) T he

end SHEClosed.Actual
