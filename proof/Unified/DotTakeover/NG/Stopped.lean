import Unified.DotTakeover.NTA.Slots
import Unified.DotTakeover.NTA.Paper
import Unified.DotTakeover.NG.Reuse
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal
namespace Unified.NG
open Theory09
open _root_.Theory05.Walsh.Grid

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}
    [F.IsRightContinuous] [F.IsComplete P]

/- The very same sequence, including both heat slots and the exact unit bound
from normalized tensor approximation, satisfies all four stopped Gaussian
identities.  The theorem is uniform in the choice of smooth input kernel. -/
open scoped ContDiff in
theorem gaussian_tensor_family (S : Gaussian.Solution W γ μ X u) (ha : 0 < a)
    {n : ℕ} (hn : 0 < n) (T t : ℝ≥0) {h : ℝ} (hh : a ≤ h) (c k x : ℝ)
    {B : ℝ → ℝ} (hB : ContDiffOn ℝ 2 B (Ioi 0)) (hm : Measurable B)
    (hi : ∀ z, 0 < z → IntervalIntegrable B volume 0 z)
    {G : NTA.Field2} (hg : ContDiff ℝ ∞ G) (hu : ∀ p, |G p| ≤ 1)
    (hb : NTA.BoundedDerivatives G) :
    ∃ K : ℕ → NTA.Kernel, NTA.Approximation (NTA.heat h x) G K ∧
      (let U := fun j => weightedKernel h k x (K j)
       let V := weightedKernel h k x (fun y z => G (y,z))
       TendstoUniformly (fun j (p : NTA.Plane) => slot (U j) p.1 p.2)
         (fun p => slot V p.1 p.2) atTop ∧
       TendstoUniformly (fun j (p : NTA.Plane) => slot (fun y z => U j z y) p.1 p.2)
         (fun p => slot (fun y z => V z y) p.1 p.2) atTop) ∧
      ∀ j (i : Fin 4),
        let V := shapeValue B i c h k x (K j)
        Formula P μ X u γ (shapeStop X u a (2*γ) n T t) t V
          (shapeHeat B i c h k x (K j)) (rightSecond V) := by
  obtain ⟨K,hK⟩ := NTA.normalized_tensor_approximation (ha.trans_le hh) x hg hu hb
  exact ⟨K,hK,hK.heat_slots hg k,fun j i =>
    gaussian_four S ha hn T t hh c k x hB hm hi (hK.sums j) i⟩

#print axioms gaussian_tensor_family
end Unified.NG
