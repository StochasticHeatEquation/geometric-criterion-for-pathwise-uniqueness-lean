import RigidClosure.PhysicalSequences
import Actual.FullSolution

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law}

open SHEClosed.Actual.Regularity

theorem box_start_ne_zero {μ : FM} (hl : 0 < L) (hm : inBox L μ) : μ ≠ 0 := by
  intro hz
  have z := hm.1
  rw [hz,Local17.Physical.moment_zero] at z
  exact (inv_pos.mpr hl).not_ge z

/-- No simultaneous choice of continuous representatives, zero
exception, or additional initial mass hypothesis is needed in the box. -/
theorem weak_pair_in_box {Ω : Type v} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ ν : FM} {X U : Paths.Process Ω} {u v₀ : Paths.Field Ω}
    (hl : 0 < L) (hm : inBox L μ) (hn : inBox L ν) :
    sameDriver i γ P F μ ν X U u v₀ ↔
      Unified.AbsorbedSpectral.sameWeakDriver i γ P F μ ν X U u v₀ := by
  have pm := box_start_ne_zero hl hm
  have pn := box_start_ne_zero hl hn
  cases i with
  | none =>
    constructor
    · rintro ⟨W,hx,hy⟩
      exact ⟨W,hx.weakSolution,hy.weakSolution⟩
    · rintro ⟨W,hx,hy⟩
      exact ⟨W,(gaussian_iff pm).mpr hx,(gaussian_iff pn).mpr hy⟩
  | some α =>
    constructor
    · rintro ⟨N,hx,hy⟩
      exact ⟨N,hx.weakSolution,hy.weakSolution⟩
    · rintro ⟨N,hx,hy⟩
      exact ⟨N,(stable_iff pm).mpr hx,(stable_iff pn).mpr hy⟩

theorem rigid_gaussian_weak_sequence (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} none hg) (powerIndex 2 γ) ρ Φ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    {Ω : ℕ → Type v} [m : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [pr : ∀ n, IsProbabilityMeasure (P n)]
    (F : ∀ n, Filtration ℝ≥0 (m n)) [rc : ∀ n, (F n).IsRightContinuous]
    [ic : ∀ n, (F n).IsComplete (P n)]
    (W : ∀ n, WhiteNoise (P n) (F n))
    (μ ν : ℕ → FM) (X U : ∀ n, Paths.Process (Ω n)) (u v₀ : ∀ n, Paths.Field (Ω n))
    (hm : ∀ n, L⁻¹ ≤ moment (μ n) 1 ∧ moment (μ n) 128 ≤ L)
    (hn : ∀ n, L⁻¹ ≤ moment (ν n) 1 ∧ moment (ν n) 128 ≤ L)
    (hx : ∀ n, Gaussian.WeakSolution (W n) γ (μ n) (X n) (u n))
    (hy : ∀ n, Gaussian.WeakSolution (W n) γ (ν n) (U n) (v₀ n)) :
    (∀ n, 0 ≤ Real.sqrt (Φ (μ n) * Φ (ν n)) -
        ∫ ω, Real.sqrt (((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex 2 γ) 0 (X n t.toNNReal ω))) *
          ((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex 2 γ) 0 (U n t.toNNReal ω)))) ∂P n) ∧
    (Tendsto (fun n => Real.sqrt (Φ (μ n) * Φ (ν n)) -
        ∫ ω, Real.sqrt (((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex 2 γ) 0 (X n t.toNNReal ω))) *
          ((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex 2 γ) 0 (U n t.toNNReal ω)))) ∂P n) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ ω, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|(u n r.toNNReal ω y : ℝ) - (v₀ n r.toNNReal ω y : ℝ)| ^ γ)
          ∂volume ∂volume ∂P n) atTop (𝓝 0)) := by
  exact rigid_gaussian_sequence hg e a hl ht P F W μ ν X U u v₀ hm hn
    (fun n => (gaussian_iff (box_start_ne_zero hl (hm n))).mpr (hx n))
    (fun n => (gaussian_iff (box_start_ne_zero hl (hn n))).mpr (hy n))

theorem rigid_stable_weak_sequence {α : Stable.Index} (hg : 1/α.val ≤ γ ∧ γ < 1)
    (e : Spectral (orderedKernel.{v} (some α) hg) (powerIndex α.val γ) ρ Φ)
    (a : chartData Φ) (hl : 0 < L) (ht : t ∈ Ioo (0:ℝ) 1)
    {Ω : ℕ → Type v} [m : ∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [pr : ∀ n, IsProbabilityMeasure (P n)]
    (F : ∀ n, Filtration ℝ≥0 (m n)) [rc : ∀ n, (F n).IsRightContinuous]
    [ic : ∀ n, (F n).IsComplete (P n)]
    (N : ∀ n, Stable.MarkedPRM α (P n) (F n))
    (μ ν : ℕ → FM) (X U : ∀ n, Paths.Process (Ω n)) (u v₀ : ∀ n, Paths.Field (Ω n))
    (hm : ∀ n, L⁻¹ ≤ moment (μ n) 1 ∧ moment (μ n) 128 ≤ L)
    (hn : ∀ n, L⁻¹ ≤ moment (ν n) 1 ∧ moment (ν n) 128 ≤ L)
    (hx : ∀ n, Stable.LocalWeakSolution (N n) γ (μ n) (X n) (u n))
    (hy : ∀ n, Stable.LocalWeakSolution (N n) γ (ν n) (U n) (v₀ n)) :
    (∀ n, 0 ≤ Real.sqrt (Φ (μ n) * Φ (ν n)) -
        ∫ ω, Real.sqrt (((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex α.val γ) 0 (X n t.toNNReal ω))) *
          ((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex α.val γ) 0 (U n t.toNNReal ω)))) ∂P n) ∧
    (Tendsto (fun n => Real.sqrt (Φ (μ n) * Φ (ν n)) -
        ∫ ω, Real.sqrt (((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex α.val γ) 0 (X n t.toNNReal ω))) *
          ((1-t)^(-ρ) * Φ (focus (1-t) (powerIndex α.val γ) 0 (U n t.toNNReal ω)))) ∂P n) atTop (𝓝 0) →
      ∀ I : Set ℝ, IsCompact I → Tendsto (fun n =>
        ∫ ω, ∫ r in Ioo (0:ℝ) t, ∫ y in I,
          min 1 (|(u n r.toNNReal ω y : ℝ) - (v₀ n r.toNNReal ω y : ℝ)| ^ γ)
          ∂volume ∂volume ∂P n) atTop (𝓝 0)) := by
  exact rigid_stable_sequence hg e a hl ht P F N μ ν X U u v₀ hm hn
    (fun n => (stable_iff (box_start_ne_zero hl (hm n))).mpr (hx n))
    (fun n => (stable_iff (box_start_ne_zero hl (hn n))).mpr (hy n))

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.box_start_ne_zero
#print axioms Unified.JointTransport.Rigidity.box_start_ne_zero
#check @Unified.JointTransport.Rigidity.weak_pair_in_box
#print axioms Unified.JointTransport.Rigidity.weak_pair_in_box
#check @Unified.JointTransport.Rigidity.rigid_gaussian_weak_sequence
#print axioms Unified.JointTransport.Rigidity.rigid_gaussian_weak_sequence
#check @Unified.JointTransport.Rigidity.rigid_stable_weak_sequence
#print axioms Unified.JointTransport.Rigidity.rigid_stable_weak_sequence
