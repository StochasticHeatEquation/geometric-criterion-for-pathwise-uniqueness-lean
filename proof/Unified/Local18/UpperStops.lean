import Unified.Local18.Stops09
import Unified.ConvMild

/-! Removing the upper cutoffs uses the original clocks, before any
stopping of the shape generator. The level is indexed by n+1. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Cuts
variable {Y : Clock.Trajectory} {T t : ℝ≥0} {j a : ℝ}


omit m in
theorem square_finite {ω : Ω} (h : MemLp (fun p : ℝ × ℝ =>
    (u p.1.toNNReal ω p.2 : ℝ)) 2 (Clock.spaceTime T)) :
    (∫⁻ p, Clock.power u 2 ω p ∂Clock.spaceTime T) < ∞ := by
  have b := lintegral_rpow_eNorm_lt_top_of_eLpNorm_lt_top (p := 2) (by norm_num)
    (by norm_num) h.eLpNorm_lt_top
  simpa only [Clock.power,Real.eNorm_eq_ofReal_abs,abs_of_nonneg (NNReal.coe_nonneg _),
    ENNReal.ofReal_coe_nnreal,ENNReal.toReal_ofNat] using b

omit m in
theorem high_energy_off (H : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) (h : pathEnergy H T ω < ∞) :
    ∀ᶠ n : ℕ in atTop, (T : WithTop ℝ≥0) ≤ energyStop H (n+1) ω := by
  obtain ⟨k,hk⟩ := ENNReal.exists_nat_gt h.ne
  filter_upwards [eventually_ge_atTop k] with n hn
  rw [← not_lt,energyStop_lt_iff]
  rintro ⟨s,hs,he⟩
  exact he.not_ge ((pathEnergy_mono H ω hs.le).trans
    (hk.le.trans (Nat.cast_le.mpr (hn.trans (Nat.le_succ _)))))

theorem high_mass_off (hy : IsCadlag Y) (T : ℝ≥0) :
    ∀ᶠ n : ℕ in atTop, Clock.massStop Y T (n+1) = T := by
  obtain ⟨k,hk⟩ := Clock.below_some_level hy T
  filter_upwards [eventually_ge_atTop k] with n hn
  exact Clock.massStop_eq fun s hs => (hk s hs).trans_le
    (Nat.cast_le.mpr (hn.trans (Nat.le_succ _)))

theorem upper_stops_off (hu : Paths.PredictableField F.predictable u) (hj : 0 ≤ j)
    {ω : Ω} (hy : IsCadlag (fun s => X s ω))
    (hc : (∫⁻ p, Clock.power u j ω p ∂Clock.spaceTime T) < ∞)
    (hs : MemLp (fun p : ℝ × ℝ => (u p.1.toNNReal ω p.2 : ℝ)) 2 (Clock.spaceTime T)) :
    ∀ᶠ n : ℕ in atTop, Clock.massStop (fun s => X s ω) T (n+1) = T ∧
      (T : WithTop ℝ≥0) ≤ energyStop (rootRate u j) (n+1) ω ∧
      (T : WithTop ℝ≥0) ≤ energyStop (rootRate u 2) (n+1) ω := by
  have h₂ := square_finite hs
  rw [← pathEnergy_power hu hj] at hc
  rw [← pathEnergy_power hu (by norm_num : (0:ℝ) ≤ 2)] at h₂
  exact (high_mass_off hy T).and ((high_energy_off _ _ hc).and (high_energy_off _ _ h₂))

end Unified.Local18
