import Unified.ClockStop
import Unified.ClockNoise
import Mathlib.Probability.Process.LocalProperty
import Mathlib.Probability.Martingale.Basic

open MeasureTheory ProbabilityTheory Real Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Clock

open Unified.Paths
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {M : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

/-- A true martingale starting at zero has centered terminal value. -/
theorem terminal_mean_zero (h : Martingale M F P) (hz : M 0 = 0) (T : ℝ≥0) :
    (∫ ω, M T ω ∂P) = 0 := by
  have he := h.setIntegral_eq (show (0 : ℝ≥0) ≤ T from bot_le) MeasurableSet.univ
  rw [setIntegral_univ, setIntegral_univ, hz] at he
  simpa using he.symm

/-- For a local martingale bounded above on a finite horizon, the expected
gap below the upper bound is at most the bound. We keep the integral
nonnegative throughout the removal of localization. -/
theorem gap_estimate (hl : Locally (fun Z => Martingale Z F P) F M P) (hz : M 0 = 0)
    {B : ℝ} (hb : ∀ᵐ ω ∂P, ∀ s ≤ T, M s ω ≤ B) :
    AEMeasurable (fun ω => ENNReal.ofReal (B - M T ω)) P ∧
    (∫⁻ ω, ENNReal.ofReal (B - M T ω) ∂P) ≤ ENNReal.ofReal B := by
  obtain ⟨τ,hτ,hm⟩ := hl
  let Z (n : ℕ) := stoppedProcess (fun i => {ω | ⊥ < τ n ω}.indicator (M i)) (τ n)
  have h₀ (n : ℕ) : Z n 0 = 0 := by
    funext ω
    change stoppedProcess _ _ _ _ = _
    rw [stoppedProcess_eq_of_le (show ((0 : ℝ≥0) : WithTop ℝ≥0) ≤ τ n ω from bot_le), hz]
    simp
  have hb' (n : ℕ) : 0 ≤ᵐ[P] (fun ω => B - Z n T ω) := by
    filter_upwards [hb] with ω hω
    apply sub_nonneg.mpr
    by_cases h : ⊥ < τ n ω
    · have hu : min (T : WithTop ℝ≥0) (τ n ω) ≠ ⊤ :=
        ((min_le_left ..).trans_lt (WithTop.coe_lt_top T)).ne
      unfold Z stoppedProcess
      dsimp only
      rw [indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from h)]
      exact hω _ ((WithTop.untopA_le_iff hu).mpr (min_le_left ..))
    · unfold Z stoppedProcess
      dsimp only
      rw [indicator_of_notMem (show ω ∉ {ω | ⊥ < τ n ω} from h)]
      simpa [hz] using hω 0 bot_le
  let G (n : ℕ) (ω : Ω) := ENNReal.ofReal (B - Z n T ω)
  have hi (n : ℕ) : Integrable (fun ω => B - Z n T ω) P :=
    (integrable_const B).sub ((hm n).integrable T)
  have hG (n : ℕ) : AEMeasurable (G n) P := (hi n).aemeasurable.ennreal_ofReal
  have he (n : ℕ) : (∫⁻ ω, G n ω ∂P) = ENNReal.ofReal B := by
    unfold G
    rw [← ofReal_integral_eq_lintegral_ofReal (hi n) (hb' n),
      integral_sub (integrable_const B) ((hm n).integrable T), terminal_mean_zero (hm n) (h₀ n)]
    simp
  have hlim : (fun ω => ENNReal.ofReal (B - M T ω)) =ᵐ[P]
      (fun ω => liminf (fun n => G n ω) atTop) := by
    filter_upwards [hτ.tendsto_top] with ω hω
    have hconv : Tendsto (fun n => G n ω) atTop (𝓝 (ENNReal.ofReal (B - M T ω))) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [hω.eventually (lt_mem_nhds (WithTop.coe_lt_top T))] with n hn
      have hp : ⊥ < τ n ω := bot_le.trans_lt hn
      unfold G Z
      rw [stoppedProcess_eq_of_le hn.le, indicator_of_mem (show ω ∈ {ω | ⊥ < τ n ω} from hp)]
    exact hconv.liminf_eq.symm
  refine ⟨(AEMeasurable.liminf hG).congr hlim.symm, ?_⟩
  rw [lintegral_congr_ae hlim]
  apply (lintegral_liminf_le' hG).trans
  simp [he]

variable {a γ : ℝ} {rate : ℝ → ℝ} {X : Process Ω} {u : Paths.Field Ω}

/-- The exponential Itô formula stopped at a mass crossing. The witness D is
the actual nonnegative drift integral up to the stop. Its expectation and
the unstopped clock are not assumed finite. -/
def ExponentialIto (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (rate : ℝ → ℝ) (γ : ℝ) (X : Process Ω) (u : Paths.Field Ω) : Prop :=
  ∀ L R : ℕ, ∃ M : ℝ≥0 → Ω → ℝ, M 0 = 0 ∧ Locally (fun Z => Martingale Z F P) F M P ∧
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, let Y := fun s => X s ω
                        let S := massStop Y t L
                        ∃ D : ℝ≥0, noiseDrift rate γ Y u ω R S = (D : ℝ≥0∞) ∧
                          laplace R (Y S) = laplace R (Y 0) + M t ω - heatCost Y R S + (D : ℝ)

def budget (C : ℝ) (L R : ℕ) (T : ℝ≥0) :=
  1 + 1/2 * (C / ((R:ℝ)+1)^2 * L) * (T:ℝ)

/-- Use the heat estimate to bound the local martingale from above by
the same deterministic constant that dominates its sum with the noise drift. -/
theorem stopped_bound {C : ℝ} (hC : 0 ≤ C) {R L : ℕ}
    (hb : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C / ((R:ℝ)+1)^2)
    {Y : Trajectory} (hy : IsCadlag Y) {s : ℝ≥0} (hs : s ≤ T)
    {v : ℝ} {D : ℝ≥0} (he : laplace R (Y (massStop Y s L)) =
      laplace R (Y 0) + v - heatCost Y R (massStop Y s L) + (D : ℝ)) :
    v + D ≤ budget C L R T := by
  have h₁ := heatCost_le hy (le_refl (massStop Y s L)) hC hb
  have h₂ := mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr hs)
    (by positivity : 0 ≤ 1/2 * (C / ((R:ℝ)+1)^2 * L))
  have h₃ : 0 ≤ laplace R (Y 0) := (exp_pos _).le
  unfold budget
  linarith [laplace_le_one R (Y (massStop Y s L))]

theorem local_estimate (hX : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hIto : ExponentialIto P F rate γ X u)
    {C : ℝ} (hC : 0 ≤ C) (L R : ℕ) (T : ℝ≥0)
    (hb : ∀ y, ‖deriv (deriv (test R)) y‖ ≤ C / ((R:ℝ)+1)^2) :
    ∃ G : Ω → ℝ≥0∞, AEMeasurable G P ∧ (∫⁻ ω, G ω ∂P) ≤ ENNReal.ofReal (budget C L R T) ∧
      ∀ᵐ ω ∂P, noiseDrift rate γ (fun s => X s ω) u ω R
        (massStop (fun s => X s ω) T L) ≤ G ω := by
  obtain ⟨M,hz,hl,he⟩ := hIto L R
  have hbound : ∀ᵐ ω ∂P, ∀ s ≤ T, M s ω ≤ budget C L R T := by
    filter_upwards [hX,he] with ω hx hω s hs
    obtain ⟨D,_,hD⟩ := hω s
    exact (le_add_of_nonneg_right D.2).trans (stopped_bound hC hb hx hs hD)
  obtain ⟨hm,hi⟩ := gap_estimate hl hz hbound
  refine ⟨_,hm,hi,?_⟩
  filter_upwards [hX,he] with ω hx hω
  obtain ⟨D,hd,hD⟩ := hω T
  rw [hd, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (le_sub_iff_add_le'.mpr (stopped_bound hC hb hx le_rfl hD))

/-- The spatial cutoff and auxiliary martingale localization have been removed.
Only the local exponential identity is required beyond the path clauses. -/
theorem finite_of_exponentialIto {μ : FiniteMeasure ℝ} (h : PathData P F a μ X u)
    (hr : PowerRate a rate) (hj : 0 ≤ a*γ) (hi : ExponentialIto P F rate γ X u)
    (T : ℝ≥0) : ∀ᵐ ω ∂P, (∫⁻ p, power u (a*γ) ω p ∂spaceTime T) < ∞ := by
  obtain ⟨C,hC,hb⟩ := test_second_bound
  choose G hm hG hd using fun L R => local_estimate h.cadlag hi hC L R T (hb R)
  let A (L R : ℕ) (ω : Ω) := ENNReal.ofReal (exp L) * G L R ω
  refine finite_of_local_bounds T u (a*γ) h.cadlag
    (ae_of_all _ fun ω => (measurable_power h.predictable _ ω).aemeasurable)
    A (fun L R => aemeasurable_const.mul (hm L R)) ?_ ?_
  · intro L
    refine ⟨ENNReal.ofReal (exp L) * ENNReal.ofReal (budget C L 0 T),
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top, ?_⟩
    filter_upwards with R
    unfold A
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply mul_le_mul_right
    apply (hG L R).trans
    apply ENNReal.ofReal_le_ofReal
    have hR : 1 ≤ ((R:ℝ)+1)^2 := one_le_pow₀ (le_add_of_nonneg_left (by positivity))
    unfold budget
    simp only [Nat.cast_zero, zero_add, one_pow, div_one]
    gcongr
    exact div_le_self hC hR
  · have hd' := ae_all_iff.mpr (fun L => ae_all_iff.mpr (hd L))
    filter_upwards [h.cadlag,hd'] with ω hx hω L hbelow
    filter_upwards with R
    have hD := hω L R
    rw [massStop_eq hbelow] at hD
    exact (core_le_noise hx hbelow hr hj u ω R).trans (mul_le_mul_right hD _)

/-- Uniform-in-cutoff estimate for the stopped nonnegative noise drift,
with the sharper inverse-square error before passing to infinity. -/
theorem expected_noise_bound (hX : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hIto : ExponentialIto P F rate γ X u) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (L R : ℕ) (T : ℝ≥0),
      (∫⁻ ω, noiseDrift rate γ (fun s => X s ω) u ω R
        (massStop (fun s => X s ω) T L) ∂P) ≤ ENNReal.ofReal (budget C L R T) := by
  obtain ⟨C,hC,hb⟩ := test_second_bound
  refine ⟨C,hC,fun L R T => ?_⟩
  obtain ⟨G,_,hG,hbound⟩ := local_estimate hX hIto hC L R T (hb R)
  exact (lintegral_mono_ae hbound).trans hG

theorem all_horizons_of_exponentialIto {μ : FiniteMeasure ℝ} (h : PathData P F a μ X u)
    (hr : PowerRate a rate) (hj : 0 ≤ a*γ) (hi : ExponentialIto P F rate γ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (a*γ) ω p ∂spaceTime T) < ∞ := by
  filter_upwards [ae_all_iff.mpr (fun n : ℕ => finite_of_exponentialIto h hr hj hi n)] with ω hw
  intro T
  obtain ⟨n,hn⟩ := exists_nat_gt T
  refine lt_of_le_of_lt (lintegral_mono' ?_ le_rfl) (hw n)
  exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right
    (NNReal.coe_le_coe.mpr hn.le)) le_rfl) le_rfl

theorem stable_clock_of_ito {μ : FiniteMeasure ℝ} {α : Stable.Index}
    (h : PathData P F α.val μ X u) (hγ : 0 ≤ γ)
    (hi : ExponentialIto P F (stableRate α) γ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (α.val*γ) ω p ∂spaceTime T) < ∞ :=
  all_horizons_of_exponentialIto h (stableRate_power α)
    (mul_nonneg (zero_le_one.trans α.property.1.le) hγ) hi

theorem gaussian_clock_of_ito {μ : FiniteMeasure ℝ} (h : PathData P F 2 μ X u)
    (hγ : 0 ≤ γ) (hi : ExponentialIto P F gaussianRate γ X u) :
    ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ p, power u (2*γ) ω p ∂spaceTime T) < ∞ :=
  all_horizons_of_exponentialIto h gaussianRate_power (by positivity) hi

end Unified.Clock
