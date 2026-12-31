import Unified.L15Boundary.CriticalWhiteDual
import Unified.L15Boundary.CriticalWhiteDetermine
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified
open Unified.Local17.Physical
open Unified.Theory01.PowerHeat
open G04.Dual G04.Dual.Grid
open SHEClosed.Actual.Tight.Series
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.BoundaryFive
namespace CriticalWhite
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {N : WhiteNoise P F} {ν : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem linear_read_tendsto (hx : Gaussian.WeakSolution N (1/2) ν X u)
    {t : ℝ≥0} (ht : 0 < t)
    (f : ℝ →ᵇ ℝ) (hf : ∀ y, 0 ≤ f y) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f)
    (μ : FM) (hμ : μ.toMeasure = volume.withDensity (fun x => ENNReal.ofReal (f x)))
    (W : G04.Dual.Iterate.Family) (hw : GlobalLaw 2 1 W)
    (L C : ℝ)
    (ho : ∀ T : ℝ≥0, Outcome NoJump.P NoJump.F f μ (NoJump.V W μ) (NoJump.density W μ 2 C T)
      (fun _ => ⊤) (fun _ => []) 2 (1/2) .linear 1 L C T)
    (hb : (∫ y, f y)/L + Real.exp L/C < 1) :
    Tendsto (fun a : ℝ≥0 => dualRead W μ ν t a) (𝓝[>] 0)
      (𝓝 (∫ ω, Real.exp (-Gaussian.pair (X t ω) f) ∂P)) := by
  have hTV := SHEClosed.Actual.gaussian_shifted_tv hx 0
  have hE : Tendsto (fun a : ℝ≥0 => ‖f‖ *
    (∫⁻ ω, SHEClosed.Actual.variation (X 0 ω) (X a ω) a ∂P).toReal)
    (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    have h := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hTV
    simpa only [Function.comp_def,zero_add,ENNReal.toReal_zero,mul_zero] using h.const_mul ‖f‖
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hE.eventually (gt_mem_nhds hε),self_mem_nhdsWithin,
    (eventually_lt_nhds ht).filter_mono nhdsWithin_le_nhds] with a ha hpos hlt
  rw [Real.dist_eq,abs_sub_comm]
  exact (linear_read_error hx ht hpos hlt f hf hs hc μ hμ W hw L C (ho (t-a)) hb).trans_lt ha

/-- At the branching endpoint the three actual weak processes may use one
original noise. Their one-time Laplace reads multiply via a single, actual,
deterministic dual family. There is no extra correlation or independence
assumption on the forward solutions. -/
theorem actual_three_laplace_mul {δ : FM} {Y Z : Paths.Process Ω}
    {v w : Paths.Field Ω}
    (hx : Gaussian.WeakSolution N (1/2) ν X u)
    (hy : Gaussian.WeakSolution N (1/2) δ Y v)
    (hz : Gaussian.WeakSolution N (1/2) (ν+δ) Z w)
    {t : ℝ≥0} (ht : 0 < t)
    (f : ℝ →ᵇ ℝ) (hf : ∀ y, 0 ≤ f y) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) :
    (∫ ω, Real.exp (-Gaussian.pair (Z t ω) f) ∂P) =
      (∫ ω, Real.exp (-Gaussian.pair (X t ω) f) ∂P) *
      (∫ ω, Real.exp (-Gaussian.pair (Y t ω) f) ∂P) := by
  obtain ⟨pr,fc,fr,μ,hμ,hm,W,hw,H⟩ := G04.Dual.linear_from_f
    (α:=2) (γ:=1/2) (by norm_num) (by norm_num) (by norm_num) f hf hs hc
  let s := ∫ y, f y
  let L := 2*(1+s)
  let C := 4*Real.exp L
  have h0 : 0 ≤ s := integral_nonneg hf
  have hL : 1 + (∫ y, f y) < L := by
    change 1+s < 2*(1+s)
    linarith
  have hLp : 0 < L := by unfold L; positivity
  have hCp : 0 < C := by unfold C; positivity
  have hbudget : (∫ y, f y)/L + Real.exp L/C < 1 := by
    have h1 : s/L < 1/2 := (div_lt_iff₀ hLp).mpr (by unfold L; linarith)
    have h2 : Real.exp L/C = 1/4 := by
      unfold C
      field_simp
    change s/L + Real.exp L/C < 1
    linarith
  have hu (T : ℝ≥0) := H 1 L C T (by norm_num) hL hCp
  have a := linear_read_tendsto hx ht f hf hs hc μ hμ W hw L C hu hbudget
  have b := linear_read_tendsto hy ht f hf hs hc μ hμ W hw L C hu hbudget
  have c := linear_read_tendsto hz ht f hf hs hc μ hμ W hw L C hu hbudget
  have d := (a.mul b).congr' (show (fun a => dualRead W μ ν t a * dualRead W μ δ t a) =ᶠ[𝓝[>] (0:ℝ≥0)]
      (fun a => dualRead W μ (ν+δ) t a) from by
    filter_upwards [self_mem_nhdsWithin] with a ha
    exact (dualRead_add W μ ν δ t a ha).symm)
  exact tendsto_nhds_unique c d

/-- The actual ordered Gaussian solution family with the original common
white driver realizes the three starts, and the already-identified original
orderedKernel is used for each fixed-time marginal. -/
theorem gaussian_kernel_laplace_mul
    (hg : 1 / orderedAlpha none ≤ (1/2:ℝ) ∧ (1/2:ℝ) < 1)
    {t : ℝ≥0} (ht : 0 < t) (ν δ : FM) (hn : ν ≠ 0) (hd : δ ≠ 0)
    (f : ℝ →ᵇ ℝ) (hf : ∀ x, 0 ≤ f x) (hs : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (hc : HasCompactSupport f) :
    measureLaplace (orderedKernel.{0} none hg t (ν+δ)) f =
      measureLaplace (orderedKernel.{0} none hg t ν) f *
      measureLaplace (orderedKernel.{0} none hg t δ) f := by
  let M : Fin 3 → FM := ![ν,δ,ν+δ]
  obtain ⟨S,m,P,pr,F,fc,fr,W,X,u,path,ord⟩ :=
    gaussian_ordered_power M (γ:=(1/2:ℝ)) (by norm_num) (by norm_num)
  letI : MeasurableSpace S := m
  letI : IsProbabilityMeasure P := pr
  letI : F.IsComplete P := fc
  letI : F.IsRightContinuous := fr
  have hx : Gaussian.WeakSolution W (1/2) ν (X 0) (u 0) := by
    simpa only [M,Matrix.cons_val_zero] using (path 0).1
  have hy : Gaussian.WeakSolution W (1/2) δ (X 1) (u 1) := by
    simpa [M] using (path 1).1
  have hz : Gaussian.WeakSolution W (1/2) (ν+δ) (X 2) (u 2) := by
    simpa [M] using (path 2).1
  have hsum : ν+δ ≠ 0 := by
    intro e
    apply hn
    apply Subtype.ext
    have le : ν.toMeasure ≤ (ν+δ).toMeasure := fun _ => le_self_add
    rw [e] at le
    exact le_antisymm le (fun _ => bot_le)
  have e (ρ : FM) (hρ : ρ ≠ 0) {j : Fin 3}
      (h : Gaussian.WeakSolution W (1/2) ρ (X j) (u j)) :
      measureLaplace (orderedKernel.{0} none hg t ρ) f =
        ∫ ω, Real.exp (-Gaussian.pair (X j t ω) f) ∂P := by
    obtain ⟨hm,law⟩ := ordered_weak_law (i:=none) hg hρ
      (show orderedWeak none (1/2) P F ρ (X j) from ⟨W,u j,h⟩) t
    unfold measureLaplace
    rw [← law,integral_map hm.aemeasurable (Resolve.measurable_laplace f hf).aestronglyMeasurable]
  rw [e (ν+δ) hsum hz,e ν hn hx,e δ hd hy]
  exact actual_three_laplace_mul hx hy hz ht f hf hs hc

/-- Full requested scalar splitting at the original critical Gaussian
branch, in fact for every positive time. -/
theorem gaussian_critical_scalarSplit_all
    (hg : 1 / orderedAlpha none ≤ (1/2:ℝ) ∧ (1/2:ℝ) < 1)
    (t : ℝ≥0) (ht : 0 < t) :
    ScalarSplit (orderedKernel.{0} none hg) t := by
  letI : ∀ s, IsMarkovKernel (orderedKernel.{0} none hg s) :=
    atStart.markov (actual_states (ordered_actual.{0} hg)).1
  exact scalar_of_smooth (fun ν δ hn hd f hf hs hc => gaussian_kernel_laplace_mul hg ht ν δ hn hd f hf hs hc)

theorem gaussian_critical_scalarSplit
    (hg : 1 / orderedAlpha none ≤ (1/2:ℝ) ∧ (1/2:ℝ) < 1) :
    ScalarSplit (orderedKernel.{0} none hg) (1-(1/1024:ℝ)).toNNReal :=
  gaussian_critical_scalarSplit_all hg _ (Real.toNNReal_pos.mpr (by norm_num))

theorem gaussian_critical_localSurvival
    (hg : 1 / orderedAlpha none ≤ (1/2:ℝ) ∧ (1/2:ℝ) < 1) :
    localSurvival (orderedKernel.{0} none hg) (powerIndex (orderedAlpha none) (1/2)) (1/1024) := by
  apply local_of_scalar (i:=none) (by norm_num [orderedAlpha]) hg (by norm_num)
  exact gaussian_critical_scalarSplit hg

#print axioms linear_read_tendsto
#print axioms actual_three_laplace_mul
#print axioms gaussian_kernel_laplace_mul
#print axioms gaussian_critical_scalarSplit_all
#print axioms gaussian_critical_scalarSplit
#print axioms gaussian_critical_localSurvival
end CriticalWhite
end SHEUnified.BoundaryFive
