import Unified.Local18.DriverGrid
import Unified.Local18.OrderedSamples
import Unified.HolderTrace
import Unified.HolderDrivers

/-!
Actual Gaussian and stable solution hypotheses. Only the law at t = 1
has to match the kernel, separately for each nonzero initial measure.
No uniqueness of the full path law is necessary for this estimate.
-/
noncomputable section
open MeasureTheory ProbabilityTheory Set SheTheorem Unified.Shift Unified.Regular
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

theorem trace_at_lags : traceAtLags :=
  fun η h x => heat_trace (recoveredProfile η).continuous (recover_spec h) x

def whiteMarginal.{v} (Q : Kernel FM FM) (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 →
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (W : WhiteNoise P F) (X : Paths.Process Ω) (u : Paths.Field Ω),
      Gaussian.Solution W γ μ X u ∧ P.map (X 1) = Q μ

def jumpMarginal.{v} (Q : Kernel FM FM) (b : Stable.Index) (γ : ℝ) : Prop :=
  ∀ μ : FM, μ ≠ 0 →
    ∃ (Ω : Type v) (m : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (F : Filtration ℝ≥0 m) (_ : F.IsComplete P) (_ : F.IsRightContinuous)
      (N : Stable.MarkedPRM b P F) (X : Paths.Process Ω) (u : Paths.Field Ω),
      Stable.LocalSolution N γ μ X u ∧ P.map (X 1) = Q μ

def uniformSmooth (Q : Kernel FM FM) : Prop :=
  ∃ (q β : ℝ) (L : ℝ≥0∞), 1 ≤ q ∧ 1 < β ∧ L < ∞ ∧
    ∀ μ : FM, μ ≠ 0 → smoothMoments (Q μ) (massScale μ) q β L

variable {Q : Kernel FM FM} {b : Stable.Index} {γ c D A R : ℝ}

theorem white_smooth.{v} (hg : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (sol : whiteMarginal.{v} Q γ) : uniformSmooth Q := by
  obtain ⟨hq,H,hH,hH',hβ⟩ := white_exponents hg
  obtain ⟨C,hC,hc⟩ := white_cond_estimates.{v} (D := 1) hg zero_lt_one hH hH'
  obtain ⟨L,hl,hu⟩ := grid_uniform.{v} (by norm_num : (1:ℝ) < 2) le_rfl
    (by norm_num) le_rfl hq hH hH' hC
  refine ⟨2/γ,H*(2/γ),L,by linarith,hβ,hl,?_⟩
  intro μ hm
  obtain ⟨Ω,m,P,prob,F,ic,ir,W,X,u,h,law⟩ := sol μ hm
  rw [← law]
  have h' := (white_start_iff.mp h).2
  refine hu μ h'.1.paths h'.2 (square_budget h'.1) ?_
  intro τ ht
  simpa only [cond_univ] using
    (hc h'.1 (B := univ) MeasurableSet.univ (by simp) ht (by simp))

theorem jump_smooth.{v} (hg : 1/b.val ≤ γ ∧ γ < 1)
    (sol : jumpMarginal.{v} Q b γ) : uniformSmooth Q := by
  obtain ⟨_,q,H,hq,hjq,hqa,hH,hH',hβ⟩ := stable_exponents b hg
  obtain ⟨r,hqr,hra⟩ := exists_between hqa
  have hj : 1 ≤ b.val * γ := by
    rw [mul_comm]
    exact (div_le_iff₀ (zero_lt_one.trans b.property.1)).mp hg.1
  obtain ⟨C,hC,hc⟩ := jump_cond_estimates.{v} (H := H) 1 hg (hq.trans hqr.le) hra
  obtain ⟨L,hl,hu⟩ := grid_uniform.{v} b.property.1 b.property.2.le hj
    ((hjq.trans hqa.le).trans b.property.2.le) (hjq.trans_lt hqr) hH hH' hC
  refine ⟨r,H*r,L,hq.trans hqr.le,hβ.trans (mul_lt_mul_of_pos_left hqr hH),hl,?_⟩
  intro μ hm
  obtain ⟨Ω,m,P,prob,F,ic,ir,N,X,u,h,law⟩ := sol μ hm
  rw [← law]
  have h' := (jump_start_iff.mp h).2
  refine hu μ h'.1.paths h'.2 h'.1.global_clock ?_
  intro τ ht
  simpa only [cond_univ] using
    (hc h'.1 (B := univ) MeasurableSet.univ (by simp) ht (by simp))

/-- No regularity, increment or Hölder estimate is assumed of the kernel.
The backward witness has its own universe and can use a different space. -/
theorem driver_unit_upper.{v,w,z} (K : ℝ≥0 → Kernel FM FM) [IsMarkovKernel (K 1)]
    (sol : (1/(2:ℝ) ≤ γ ∧ whiteMarginal.{v} (K 1) γ) ∨
      ∃ b : Stable.Index, 1/b.val ≤ γ ∧ jumpMarginal.{v} (K 1) b γ)
    (i : Integrable (fun η => HeatStart.evolve η 1 0) (K 1 0))
    (mean : (∫ η, HeatStart.evolve η 1 0 ∂K 1 0) = HeatStart.evolve 0 2 0)
    (me : MeasurableSet unitEvent) (ord : orderedSamples.{z} (K 1))
    (back : ∀ μ, μ ≠ 0 → backwardAt.{w} (K 1) μ γ c D)
    (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hg : γ < 1) (hc : 0 < c) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : FM,
      (∫ ν, unitEvent.indicator (fun _ => (1 : ℝ)) ν ∂K 1 μ) ≤ C * weight μ := by
  have hu : uniformSmooth (K 1) := by
    rcases sol with ⟨lo,hw⟩ | ⟨b,lo,hj⟩
    · exact white_smooth ⟨lo,hg⟩ hw
    exact jump_smooth ⟨lo,hg⟩ hj
  obtain ⟨q,β,L,hq,hb,hl,h⟩ := hu
  have cmp := positiveOrder_of_samples (fun μ hm =>
    regular_from_smooth (h μ hm) (zero_lt_one.trans_le hq) hb hl) ord
  exact recovered_unit_upper K i mean me
    (positive_from_smooth trace_at_lags h cmp back (zero_lt_one.trans_le hq) hb hl)
    surv hq hb hl ha hr hg hc hd

end Unified.Local18
