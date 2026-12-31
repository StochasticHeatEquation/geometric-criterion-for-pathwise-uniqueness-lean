import Unified.Local16.ShortNoise
import Unified.Ucp

/-! One subsequence transfers both UCP limits on a single event,
simultaneously at every time. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Vector

variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
  {E : Type*} [NormedAddCommGroup E] {T : ℝ≥0} {X : ℕ → ℝ≥0 → Ω → E}

variable {Y : ℕ → ℝ≥0 → Ω → E} {L M : ℝ≥0 → Ω → E}

def Converges (Q : Measure Ω) (T : ℝ≥0) (X : ℕ → ℝ≥0 → Ω → E) (L : ℝ≥0 → Ω → E) :=
  ∀ r : ℝ, 0 < r →
    Tendsto (fun n => Q {ω | ∃ t ≤ T, r < ‖X n t ω - L t ω‖}) atTop (𝓝 0)

theorem pair_limit (h : Converges Q T X L) (k : Converges Q T Y M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ ω ∂Q, ∀ t ≤ T,
      Tendsto (fun n => X (φ n) t ω) atTop (𝓝 (L t ω)) ∧
      Tendsto (fun n => Y (φ n) t ω) atTop (𝓝 (M t ω)) := by
  let U := fun n t ω => max ‖X n t ω - L t ω‖ ‖Y n t ω - M t ω‖
  have ht (r : ℝ) (hr : 0 < r) :
      Tendsto (fun n => Q {ω | ∃ t ≤ T, r < |U n t ω - 0|}) atTop (𝓝 0) := by
    have he := (h r hr).add (k r hr)
    rw [add_zero] at he
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => zero_le) (fun n => le_trans (measure_mono ?_) (measure_union_le ..))
    rintro ω ⟨t,ht,hw⟩
    rw [sub_zero,abs_of_nonneg (show 0 ≤ U n t ω from (norm_nonneg _).trans (le_max_left ..))] at hw
    exact (lt_max_iff.mp hw).imp (fun h => ⟨t,ht,h⟩) (fun h => ⟨t,ht,h⟩)
  obtain ⟨φ,hφ,he⟩ := Unified.Stable.ucp_subsequence (f := U) (g := fun _ _ => 0) ht
  refine ⟨φ,hφ,?_⟩
  filter_upwards [he] with ω hw t ht'
  have hh := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hb : ∀ᶠ n in atTop, U (φ n) t ω ≤ (1/2:ℝ)^n := by
    filter_upwards [hw] with n hn
    exact (le_abs_self _).trans (by simpa using hn t ht')
  constructor <;> apply tendsto_iff_norm_sub_tendsto_zero.mpr <;>
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hh
  · exact hb.mono fun _ hn => (le_max_left ..).trans hn
  · exact hb.mono fun _ hn => (le_max_right ..).trans hn

end Unified.Local16.Vector
