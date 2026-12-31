import RigidClosure.FromOriginalSpectrum
import Unified.Local17.ZoomRescaled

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

/-- The zoom in the deficit is the paper's measure on all Borel sets. -/
theorem paper_focus_apply {Ω : Type v} (X : Paths.Process Ω) (ω : Ω)
    {h : ℝ} (hh : h ∈ Ioc (0:ℝ) 1) (k : ℝ) {A : Set ℝ} (hA : MeasurableSet A) :
    (focus h k 0 (X (1-h).toNNReal ω) : Measure ℝ) A =
    ENNReal.ofReal (h ^ (-k-1/2)) *
      (X (1-h).toNNReal ω : Measure ℝ) ((fun y => Real.sqrt h * y) '' A) := by
  simpa only [Real.coe_toNNReal _ hh.1.le,zero_add] using
    Zoom.focus_apply (Real.toNNReal_pos.mpr hh.1) k 0 (X (1-h).toNNReal ω) hA

/-- One white noise per row, shared by the two actual solutions. -/
theorem rigid_gaussian_sequence (hg : 1/2 ≤ γ ∧ γ < 1)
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
    (hx : ∀ n, Gaussian.Solution (W n) γ (μ n) (X n) (u n))
    (hy : ∀ n, Gaussian.Solution (W n) γ (ν n) (U n) (v₀ n)) :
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
  let q (n : ℕ) : Pair.{v} none γ L :=
    { Ω := Ω n, m := m n, P := P n, pr := pr n, F := F n, rc := rc n, ic := ic n,
      μ := μ n, ν := ν n, left := hm n, right := hn n,
      X := X n, U := U n, u := u n, v := v₀ n, common := ⟨W n,hx n,hy n⟩ }
  have whole := rigid_of_spectral_chart (i := none) hg e a hl ht
  exact ⟨fun n => whole.1 (q n),whole.2 q⟩

/-- One marked random measure per row, shared at the same stable index. -/
theorem rigid_stable_sequence {α : Stable.Index} (hg : 1/α.val ≤ γ ∧ γ < 1)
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
    (hx : ∀ n, Stable.LocalSolution (N n) γ (μ n) (X n) (u n))
    (hy : ∀ n, Stable.LocalSolution (N n) γ (ν n) (U n) (v₀ n)) :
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
  let q (n : ℕ) : Pair.{v} (some α) γ L :=
    { Ω := Ω n, m := m n, P := P n, pr := pr n, F := F n, rc := rc n, ic := ic n,
      μ := μ n, ν := ν n, left := hm n, right := hn n,
      X := X n, U := U n, u := u n, v := v₀ n, common := ⟨N n,hx n,hy n⟩ }
  have whole := rigid_of_spectral_chart (i := (some α)) hg e a hl ht
  exact ⟨fun n => whole.1 (q n),whole.2 q⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.paper_focus_apply
#print axioms Unified.JointTransport.Rigidity.paper_focus_apply
#check @Unified.JointTransport.Rigidity.rigid_gaussian_sequence
#print axioms Unified.JointTransport.Rigidity.rigid_gaussian_sequence
#check @Unified.JointTransport.Rigidity.rigid_stable_sequence
#print axioms Unified.JointTransport.Rigidity.rigid_stable_sequence
