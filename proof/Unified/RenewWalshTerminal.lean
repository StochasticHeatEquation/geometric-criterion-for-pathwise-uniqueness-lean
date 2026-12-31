import Unified.RenewWalshTranslate
import Unified.TailWalsh

/- The squared-error argument adapts SheTheorem.PredictableSupport
to deterministic time cutoffs and then applies the Walsh isometry.
Source: mdramdani898-lab/she-pathwise-uniqueness-lean,
ae4f831b2135af23f32fa37b850ce843a59cafef (Apache 2.0, LICENSE-SheTheorem). -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {H : ℝ≥0 → Ω → ℝ → ℝ}

namespace Transport
open Unified.Gaussian Unified.Gaussian.TailWalsh
variable (W : WhiteNoise P F) (h : PredictableField F H)
  (hf : MemLp (zeroExtendField H) 2 (μ P))

theorem upto_limit : Tendsto (fun n : ℕ => integralUpTo W h hf n)
    atTop (𝓝 (predictableIntegral W h hf)) := by
  let v (n : ℕ) := zeroExtendField (timeWindow 0 n H)
  have hv (n) : MemLp (v n) 2 (μ P) := timeWindow_memLp hf 0 n
  have ht : Tendsto (fun n => ∫ p, (v n p - zeroExtendField H p)^2 ∂μ P) atTop (𝓝 0) := by
    rw [← integral_zero _ ℝ (μ := μ P)]
    refine tendsto_integral_of_dominated_convergence (fun p => zeroExtendField H p ^ 2)
      (fun n => ((hv n).sub hf).integrable_sq.1) hf.integrable_sq
      (fun n => ae_of_all _ fun p => ?_) ?_
    · simp only [v,zeroExtendField,timeWindow]
      split_ifs <;> simp [sq_nonneg]
    have hn : ∀ᵐ p ∂μ P, p ∉ ({(0 : ℝ)} ×ˢ (univ : Set (Ω × ℝ))) := by
      rw [ae_iff]; simpa only [not_not, Set.ofPred_mem_eq] using fieldMeasure_timeSlice P 0
    filter_upwards [hn] with p hp
    have hne : p.1 ≠ 0 := by simpa using hp
    apply tendsto_const_nhds.congr'
    obtain ⟨N,hN⟩ := exists_nat_ge p.1.toNNReal
    filter_upwards [eventually_ge_atTop N] with n hn
    rcases hne.lt_or_gt with hlt | hgt
    · simp [v,zeroExtendField,hlt.not_ge]
    have hx : p.1.toNNReal ∈ Ioc 0 (n:ℝ≥0) :=
      ⟨Real.toNNReal_pos.mpr hgt,hN.trans (Nat.cast_le.mpr hn)⟩
    simp [v,zeroExtendField,hgt.le,timeWindow,hx]
  have hs : Tendsto (fun n => (hv n).toLp _) atTop (𝓝 (hf.toLp _)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hx := Real.continuous_sqrt.continuousAt.tendsto.comp ht
    simp only [Real.sqrt_zero] at hx
    apply hx.congr
    intro n
    have he : ‖(hv n).toLp _ - hf.toLp _‖ ^ 2 = ∫ p, (v n p - zeroExtendField H p)^2 ∂μ P := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← MemLp.toLp_sub]
      apply integral_congr_ae
      filter_upwards [((hv n).sub hf).coeFn_toLp] with p hp
      simp [hp,sq]
    change √(∫ p, (v n p - zeroExtendField H p)^2 ∂μ P) = _
    rw [← he,Real.sqrt_sq (norm_nonneg _)]
  exact ((closureIntegral W).continuous.tendsto _).comp
    (tendsto_subtype_rng.mpr hs :
      Tendsto (fun n : ℕ => (⟨_,(h.timeWindow 0 n).mem_closure (hv n)⟩ :
        (elementarySubspace P F).topologicalClosure)) atTop (𝓝 ⟨_,h.mem_closure hf⟩))

theorem terminal {X : Ω → ℝ}
    (he : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, integralUpTo W h hf n ω = X ω) :
    (predictableIntegral W h hf : Ω → ℝ) =ᵐ[P] X := by
  obtain ⟨j,hj,hl⟩ := (tendstoInMeasure_of_tendsto_Lp (upto_limit W h hf)).exists_seq_tendsto_ae
  filter_upwards [he,hl] with ω hw hx
  exact tendsto_nhds_unique hx (tendsto_const_nhds.congr'
    ((hj.tendsto_atTop.eventually hw).mono fun _ e => e.symm))

variable [F.IsComplete P] [F.IsRightContinuous]

theorem terminal_local (hl : LocallySquareIntegrable P H) {X : Ω → ℝ}
    (he : ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, localIntegral W h hl n ω = X ω) :
    (predictableIntegral W h hf : Ω → ℝ) =ᵐ[P] X := by
  obtain ⟨Y,he₀,hc⟩ := exists_continuous_integral W h hf
  have hy t := (he₀ t).trans (integralProcess_ae W h hf t).symm
  apply terminal
  filter_upwards [he,localIntegral_eq_continuous_version W h hl hf hc hy,
    ae_all_iff.mpr fun n : ℕ => hy n] with ω hw hu hv
  filter_upwards [hw] with n hn
  exact (hv n).symm.trans ((hu n).symm.trans hn)

theorem terminal_clipped (hl : LocallySquareIntegrable P H) (n : ℕ) (t : ℝ≥0) :
    (predictableIntegral W (clipped_pred (h.stopField (h.isStoppingTime_energyStop n)) hτ (stopping hτ t))
      (clipped_mem hτ (stopping hτ t) (h.memLp_energyStop n)) : Ω → ℝ) =ᵐ[P]
      fun ω => stoppedProcess (localIntegral W h hl) (energyStop H n) (τ ω + t) ω -
        stoppedProcess (localIntegral W h hl) (energyStop H n) (τ ω) ω := by
  have hn := h.isStoppingTime_energyStop n
  have hm := h.memLp_energyStop (P := P) n
  have hs := (localIntegral_spec W h hl).1
  let Y := stoppedProcess (localIntegral W h hl) (energyStop H n)
  have hb {R : Ω → ℝ≥0} (hr : IsStoppingTime F (fun ω => (R ω : WithTop ℝ≥0))) (k : ℕ) :
      ∀ᵐ ω ∂P, R ω ≤ k →
       integralUpTo W ((h.stopField hn).stopField hr) (stopField_memLp hr hm) k ω = Y (R ω) ω := by
    filter_upwards [integralUpTo_stopped_ae W (h.stopField hn) hm hr (hs.2 n)
      (stop_cont hs.1 _) k] with ω hw hle
    exact hw.trans (stoppedProcess_eq_of_ge (WithTop.coe_le_coe.mpr hle))
  apply terminal
  filter_upwards [ae_all_iff.mpr (hb hτ),ae_all_iff.mpr (hb (stopping hτ t)),
    ae_all_iff.mpr fun k : ℕ => Lp.coeFn_sub
      (integralUpTo W ((h.stopField hn).stopField (stopping hτ t))
        (stopField_memLp (stopping hτ t) hm) k)
      (integralUpTo W ((h.stopField hn).stopField hτ) (stopField_memLp hτ hm) k)]
    with ω hu hv he
  obtain ⟨N,hN⟩ := exists_nat_ge (τ ω + t)
  filter_upwards [eventually_ge_atTop N] with k hk
  have ht := hN.trans (Nat.cast_le.mpr hk)
  rw [integral_clipped W (h.stopField hn) hτ (stopping hτ t) hm]
  exact (he k).trans (congrArg₂ (· - ·) (hv k ht) (hu k (le_self_add.trans ht)))

end Transport
end Unified.Shift
