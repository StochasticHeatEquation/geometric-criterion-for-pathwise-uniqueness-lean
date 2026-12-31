import Unified.Local18.WindowSlice
import Unified.Local18.DyadicClock
import Unified.Local18.ThermalHit

/-! Local inputs before using either the mean property or the
geometric Laplace sum. The scaled near-region coefficient K is
independent of n. No crossing probability or next-step mass appears. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}

def localHeat (X : Paths.Process Ω) (a b R : ℝ) (n : ℕ) (z : Ω × ℝ × ℝ) :=
  backwardWindow X a b R n z.2.1.toNNReal z.1

def SplitInputs (P : Measure Ω) (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid)
    (quota : ℝ → ℕ → Measure (Ω × ℝ × ℝ) → (Ω × ℝ × ℝ → ℝ) → ℝ → Prop) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ clockFactor d * K ≤ C ∧ ∀ n : ℕ,
    let I := Ioc 0 (stepTime n / 2)
    let H := localHeat X a b R n
    let B := barrier d j C n
    let Z := ∫ s in I, fullSlice P X a b R d j C g n s
    IntegrableOn (slice P X a b R d j C g n) I ∧
    IntegrableOn (fullSlice P X a b R d j C g n) I ∧
    ∃ (W : Measure (Ω × ℝ × ℝ)) (_ : IsFiniteMeasure W) (f : Ω × ℝ × ℝ → ℝ)
      (V : Measure (ℝ × ℝ)), (∀ᵐ z ∂W, 0 ≤ f z) ∧ AEStronglyMeasurable f W ∧
      (∀ᵐ z ∂W, H z ∈ Ioc 0 B) ∧
      (∀ i, quota K n W f (probe B i)) ∧
      W.real univ ≤ Z ∧
      (∀ᵐ z ∂V, 0 < z.1 ∧ z.1 ≤ stepTime n ∧ z.2 ∉ nearWindow a b R n) ∧
      Integrable (fun z => windowHeat (heatWindow a b R n) z.1 z.2) V ∧
      (∫ z, windowHeat (heatWindow a b R n) z.1 z.2 ∂V) ≤ Z ∧
      (∫ s in I, slice P X a b R d j C g n s) ≤ (∫ z, f z ∂W) + farMean a b R n V

def SliceCosts (P : Measure Ω) (X : Paths.Process Ω) (a b R d j C : ℝ) (g : HeatGrid) : Prop :=
  SplitInputs P X a b R d j C g fun K n W f l =>
    let H := localHeat X a b R n
    let m' := liveHeat P X (lives X a b R d j C g) a b R n
    Integrable (tilted H f j l) W ∧
      (∫ z, tilted H f j l z ∂W) ≤ K * m' * l^(1-(d+j))

theorem near_integrable {S : Type*} [MeasurableSpace S] {W : Measure S} [IsFiniteMeasure W]
    {f : S → ℝ} {j : ℝ} (hj : 1 ≤ j) (mf : AEStronglyMeasurable f W)
    (hf : 0 ≤ᵐ[W] f) (hi : Integrable (fun z => f z ^ j) W) : Integrable f W := by
  refine ((integrable_const (1:ℝ)).add hi).mono' mf ?_
  filter_upwards [hf] with z hz
  change ‖f z‖ ≤ 1 + f z ^ j
  rw [Real.norm_of_nonneg hz]
  rcases le_total (f z) 1 with h|h
  · exact h.trans (le_add_of_nonneg_right (Real.rpow_nonneg hz _))
  exact (Real.self_le_rpow_of_one_le h hj).trans (le_add_of_nonneg_left zero_le_one)

theorem steps_of_poles (p : PoleMeans P F X) (ad : Adapted F X)
    (init : ∀ᵐ ω ∂P, X 0 ω = μ) (fixed : Fixed X P)
    {a b R d j C : ℝ} {g : HeatGrid} (hd : 0 < d) (hj : 1 ≤ j) (hc : 0 < C)
    (hr : 0 < R ∧ Real.exp (-(R^2)/32) ≤ smallFee d)
    (data : SliceCosts P X a b R d j C g) : Nonempty (ThermalSteps P X a b R d j C) := by
  refine ⟨⟨hr,lives X a b R d j C g,rfl,fun n => F.le _ _ (lives_meas ad a b R d j C g n),
    grid_observed p ad init fixed a b R d j C g,?_⟩⟩
  obtain ⟨K,hk,hk',cost⟩ := data
  intro n
  obtain ⟨hi,hz,W,fw,f,V,hf,if',support,lap,mw,sv,iv,mv,split⟩ := cost n
  have hm := liveHeat_nonneg P X (lives X a b R d j C g) a b R n
  have hb : 0 < barrier d j C n := by
    have := barrier_pos hc d j
    have := zero_lt_one.trans (ratio_gt_one hd)
    unfold barrier
    positivity
  obtain ⟨hij,bound⟩ := weighted_clock hb (mul_nonneg hk hm) hd hj hf
    if' support lap
  have lim := slice_upper p ad init fixed a b R d j C g n hz
  refine ⟨W,fw,f,V,hf,near_integrable hj if' hf hij,hij,bound.trans ?_,mw.trans lim,sv,iv,mv.trans lim,
    (slice_lower p ad init fixed a b R d j C g n hi).trans split⟩
  rw [← mul_assoc, mul_right_comm (clockFactor d)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk'
    (Real.rpow_nonneg hb.le _)) hm

def whiteCosts (γ R C : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω},
    Gaussian.Solution W γ μ X u → ∀ a b : ℝ, b-a = 1 →
    ∃ g : HeatGrid, SliceCosts P X a b R (2-2*γ) (2*γ) C g

theorem whiteSteps_of_costs {γ R C : ℝ} (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : 0 < R ∧ Real.exp (-(R^2)/32) ≤ smallFee (2-2*γ)) (hc : 0 < C)
    (cost : whiteCosts.{v} γ R C) : whiteSteps.{v} γ R C := by
  intro Ω m P pr F ic ir W μ X u h a b hab
  obtain ⟨g,hs⟩ := cost h a b hab
  exact steps_of_poles (white_means h) h.paths.adapted h.paths.initial h.paths.fixed
    (by linarith [hg.2]) (by linarith [hg.1]) hc hr hs

theorem white_clock_hit {G : ℝ → FM → FM} {γ k B R C : ℝ} (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (pair : whitePairs.{v} γ) (zero : whiteKernel.{v} hg 1 0 = Measure.dirac 0)
    (zoom : ZoomInputs (whiteKernel.{v} hg) G)
    (access : shapeAccess (whiteKernel.{v} hg) G ∨ zoomAccess (whiteKernel.{v} hg) G)
    (bands : positiveBands (whiteKernel.{v} hg 1) k γ B)
    (hr : 0 < R ∧ Real.exp (-(R^2)/32) ≤ smallFee (2-2*γ))
    (hc : 0 < C) (hb : 0 ≤ B) (cost : whiteCosts.{v} γ R C) :
    ∃ U : ℝ, 0 ≤ U ∧ (∀ μ, unitProbability (whiteKernel.{v} hg 1) μ ≤ U * weight μ) ∧
      boxLower (whiteKernel.{v} hg 1) :=
  canonical_thermal_hit_estimates.{v}
    (Or.inl ⟨hg,rfl,pair,whiteSteps_of_costs hg hr hc cost⟩) zero zoom access bands hr.1 hc hb

end Unified.Local18
