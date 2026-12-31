import G19DRecovery
import Actual.JointInput
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}

open scoped CompactlySupported
variable {v : Paths.Field Ω} {H : ℝ≥0 → Test → Ω → ℝ} {δ : FiniteMeasure ℝ}
    {Xn : ℕ → Λ → Space} {Jn : ℕ → (ℝ →ᵇ ℝ) → ℚ → Λ → ℝ}

/-- The prelimit is tested only by its integrated heat residual.
There is no time point evaluation on the L¹ ∩ L² path space. -/
def RationalResidual (Q : Measure Λ) (δ : FiniteMeasure ℝ) (Xn : ℕ → Λ → Space)
    (Jn : ℕ → (ℝ →ᵇ ℝ) → ℚ → Λ → ℝ) : Prop :=
  ∀ f : C_c(ℝ,ℝ), ∀ hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f,
    ∀ q : ℚ, 0 < (q : ℝ) → ∀ n, ∀ᵐ w ∂Q,
      (∫ t in (0:ℝ)..q, driftResidual (pairing read f.toBoundedContinuousFunction)
        (pairing read (SHEClosed.Actual.second f hf)) (Xn n w) t) =
      (q:ℝ) * (∫ y, f y ∂δ) + Jn n f.toBoundedContinuousFunction q w

def RampConvergence (Q : Measure Λ) [IsProbabilityMeasure Q] (P : Measure Ω)
    [IsProbabilityMeasure P] (Xn : ℕ → Λ → Space) (v : Paths.Field Ω)
    (Jn : ℕ → (ℝ →ᵇ ℝ) → ℚ → Λ → ℝ) (H : ℝ≥0 → Test → Ω → ℝ) : Prop :=
  ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
    RampLaws (fun _ => Q) P Xn (path v) (fun n => Jn n f.toBoundedContinuousFunction)
      (rampAt H f.toBoundedContinuousFunction)

theorem transferred (hp : RationalResidual Q δ Xn Jn)
    (law : RampConvergence Q P Xn v Jn H)
    (f : C_c(ℝ,ℝ)) (hf : ContDiff ℝ (↑(⊤ : ℕ∞)) f) (q : ℚ) (hq : 0 < (q : ℝ)) :
    ∀ᵐ w ∂P, (∫ t in (0:ℝ)..q, driftResidual (pairing read f.toBoundedContinuousFunction)
      (pairing read (SHEClosed.Actual.second f hf)) (path v w) t) =
      (q:ℝ) * (∫ y, f y ∂δ) + rampAt H f.toBoundedContinuousFunction q w := by
  let b := f.toBoundedContinuousFunction
  let g := SHEClosed.Actual.second f hf
  let d : Space × ℝ → ℝ :=
    fun p => (∫ t in (0:ℝ)..q, driftResidual (pairing read b) (pairing read g) p.1 t) - p.2
  have hd : Continuous d :=
    ((residual_cont coords.toL1Read hq.le b g).comp continuous_fst).sub continuous_snd
  have h := ae_const_of_law ((law f hf q hq).continuous_comp hd)
    (c := fun _ => (q:ℝ) * (∫ y, f y ∂δ))
    (fun n => (hp f hf q hq n).mono fun w hw => sub_eq_iff_eq_add.mpr hw)
    tendsto_const_nhds
  exact h.mono fun w hw => sub_eq_iff_eq_add.mp hw

/-- Recover the original difference equation, retaining the original
deterministic initial measure, including δ = 0. -/
theorem averaged_from_ramps (pv : Paths.PredictableField F.predictable v) (lv : LocalField P v)
    (hs : Tests P H) (hp : RationalResidual Q δ Xn Jn)
    (law : RampConvergence Q P Xn v Jn H) : Averaged P δ v H := by
  intro f hf
  let b := f.toBoundedContinuousFunction
  let g := SHEClosed.Actual.second f hf
  let m₀ := ∫ y, f y ∂δ
  let Y (w : Ω) (t : ℝ) := H t.toNNReal (flat b) w
  have ibp : TimeIBP P Y (rampAt H b) :=
    horizon_ibp H (fun t => H t (flat b)) b (hs.path b) (hs.zero b) (hs.blocks b)
  have he (q : ℚ) : ∀ᵐ w ∂P, 0 < (q:ℝ) →
      (∫ t in (0:ℝ)..q, driftResidual (pairing read b) (pairing read g) (path v w) t) =
        ∫ t in (0:ℝ)..q, m₀ + Y w t := by
    by_cases hq : 0 < (q:ℝ)
    · filter_upwards [transferred hp law f hf q hq,ibp.1,ibp.2 q hq] with w hw hi hq' _
      obtain ⟨N,hN⟩ := exists_nat_gt (q:ℝ)
      have hit : IntervalIntegrable (Y w) volume 0 q := (hi N).mono_set (by
        rw [uIcc_of_le hq.le,uIcc_of_le (hq.trans hN).le]
        exact Icc_subset_Icc le_rfl hN.le)
      rw [intervalIntegral.integral_add intervalIntegrable_const hit,hq',
        intervalIntegral.integral_const,sub_zero,smul_eq_mul]
      exact hw
    exact ae_of_all _ fun _ hn => (hq hn).elim
  filter_upwards [limit_rep pv lv,ibp.1,ae_all_iff.mpr he] with w hw hi hr
  have eq (φ : ℝ →ᵇ ℝ) : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), pairing read φ (path v w) t =
      ∫ y, (v t.toNNReal w y : ℝ) * φ y := by
    filter_upwards [hw] with t ht
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [hy]
  have hpw := rational_primitive_eq (fun N => residual_int coords.toL1Read
    (show (0:ℝ) ≤ N from Nat.cast_nonneg N) b g (path v w))
    (fun N => (intervalIntegrable_const (c := m₀)).add (hi N)) hr
  filter_upwards [hpw,eq b,ae_restrict_mem measurableSet_Ioi] with t heq hb ht
  have h1 : pairing read b (path v w) t = m₀ +
      1/2 * (∫ s in (0:ℝ)..t, pairing read g (path v w) s) + Y w t := by
    unfold driftResidual at heq
    rw [sub_eq_iff_eq_add.mp heq]
    abel
  rw [hb,intervalIntegral.integral_of_le (mem_Ioi.mp ht).le] at h1
  rw [integral_congr_ae (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self (eq g))] at h1
  exact h1

variable [F.IsComplete P] [F.IsRightContinuous]

theorem white_layer (B : WhiteNoise P F) (hg : 1/(2:ℝ) ≤ γ) (hk : γ < 1)
    (hu : Inputs P F 2 γ u) (pv : Paths.PredictableField F.predictable v)
    (lv : LocalField P v) :
    ∃ L : Gaussian.Multiplier B 1 (source 2 γ u v),
      ∀ {Xn : ℕ → Λ → Space} {Jn : ℕ → (ℝ →ᵇ ℝ) → ℚ → Λ → ℝ},
      RationalResidual Q δ Xn Jn → RampConvergence Q P Xn v Jn L.noise →
      ∃ Z : Paths.Process Ω, Paths.WeakData P F 2 δ Z v ∧
        (∀ᵐ w ∂P, ∀ t, (Z t w).toMeasure.real univ = total δ L.noise w t) ∧
        ∀ f, ∀ hf : Gaussian.IsTest f,
          Gaussian.WeakIdentity B 1 δ Z (source 2 γ u v) L.toInputs.predictable f hf := by
  let ig := local_source (by norm_num : (1:ℝ)<2) le_rfl hg hk hu pv lv
  let L : Gaussian.Multiplier B 1 (source 2 γ u v) := ⟨ig⟩
  refine ⟨L,fun {_ _} hp law => ?_⟩
  exact recover_white pv lv ig.predictable L (averaged_from_ramps pv lv (white_tests L) hp law)

theorem marked_layer (D : MarkedPRM a P F) (hg : 1/a.val ≤ γ) (hk : γ < 1)
    (hu : Inputs P F a.val γ u) (pv : Paths.PredictableField F.predictable v)
    (lv : LocalField P v) :
    ∃ H : ℝ≥0 → Test → Ω → ℝ,
      (∀ f, Good f → Stable.Compensated D (Stable.timeMarkField 1 (source a.val γ u v) f)
       (fun t => H t f) ∧ Adapted F (fun t => H t f) ∧ ∀ w, IsCadlag fun t => H t f w) ∧
      ∀ {Xn : ℕ → Λ → Space} {Jn : ℕ → (ℝ →ᵇ ℝ) → ℚ → Λ → ℝ},
      RationalResidual Q δ Xn Jn → RampConvergence Q P Xn v Jn H →
      ∃ Z : Paths.Process Ω, Paths.WeakData P F a.val δ Z v ∧
        (∀ᵐ w ∂P, ∀ t, (Z t w).toMeasure.real univ = total δ H w t) ∧
        ∀ f, Gaussian.IsTest f → Stable.LocalIdentity D 1 δ Z (source a.val γ u v) f := by
  let ig := local_source a.property.1 a.property.2.le hg hk hu pv lv
  obtain ⟨I,hi,_⟩ := jump_ramps D ig
  refine ⟨fun t g => I g t,hi,fun {_ _} hp law => ?_⟩
  exact recover_marked D pv lv ig hi
    (averaged_from_ramps pv lv (stable_tests ig I hi) hp law)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.RationalResidual
#print axioms SHEUnified.Group19.Triangle.RationalResidual
#check @SHEUnified.Group19.Triangle.RampConvergence
#print axioms SHEUnified.Group19.Triangle.RampConvergence
#check @SHEUnified.Group19.Triangle.transferred
#print axioms SHEUnified.Group19.Triangle.transferred
#check @SHEUnified.Group19.Triangle.averaged_from_ramps
#print axioms SHEUnified.Group19.Triangle.averaged_from_ramps
#check @SHEUnified.Group19.Triangle.white_layer
#print axioms SHEUnified.Group19.Triangle.white_layer
#check @SHEUnified.Group19.Triangle.marked_layer
#print axioms SHEUnified.Group19.Triangle.marked_layer
