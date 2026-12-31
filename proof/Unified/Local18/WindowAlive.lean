import Unified.Local18.WindowStops
import Unified.Local18.PoleMartingale

/-! Survivors defined by a strict gap below the barrier on a countable
observation set. This convention also charges a non-attained supremum. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

structure HeatGrid where
  time : ℕ → ℕ → ℝ≥0
  bound : ∀ n i, (time n i : ℝ) ≤ stepTime n / 2

def lives (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) : ℕ → Set Ω
  | 0 => univ
  | n+1 => lives X a b R d j C g n ∩ ⋃ l : ℕ, ⋂ i : ℕ,
      {ω | backwardWindow X a b R n (g.time n i) ω ≤ barrier d j C n - lag l}

theorem lives_meas (ad : Adapted F X) (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    MeasurableSet[F (stepIndex n 0)] (lives X a b R d j C g n) := by
  induction n with
  | zero => exact MeasurableSet.univ
  | succ n ih =>
    rw [lives]
    have h : ((0:ℝ≥0):ℝ) ≤ stepTime n / 2 := (half_pos (stepTime_pos n)).le
    refine (F.mono (index_next n h) _ ih).inter (MeasurableSet.iUnion fun l =>
      MeasurableSet.iInter fun i => ?_)
    apply F.mono (index_next n (g.bound n i))
    rw [backward_read]
    exact measurableSet_le ((reading_meas measurableSet_Ioo _).comp (ad _)) measurable_const

theorem grid_observed (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    observedExit P X a b R d j C (lives X a b R d j C g) n := by
  have me := lives_meas ad a b R d j C g n
  refine ⟨_, window_martingale p ad init fixed a b R n me, g.time n, g.bound n, ?_⟩
  intro c _ hc
  have ht : Tendsto lag atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨l,hl⟩ := (ht.eventually (gt_mem_nhds (sub_pos.mpr hc))).exists
  filter_upwards [ae_restrict_mem (F.le _ _ me)] with ω hω he
  by_contra! hn
  apply he
  rw [lives]
  refine ⟨hω,mem_iUnion.mpr ⟨l,mem_iInter.mpr fun i => ?_⟩⟩
  exact (hn i).le.trans (by linarith)

theorem white_means [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω} (h : Gaussian.Solution W γ μ X u) :
    PoleMeans P F X := fun n x => white_backward_pole h (lag_mem n) x

theorem white_observed [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ : ℝ} {u : Paths.Field Ω} (h : Gaussian.Solution W γ μ X u)
    (a b R d j C : ℝ) (g : HeatGrid) (n : ℕ) :
    observedExit P X a b R d j C (lives X a b R d j C g) n :=
  grid_observed (white_means h) h.paths.adapted h.paths.initial h.paths.fixed a b R d j C g n

end Unified.Local18
