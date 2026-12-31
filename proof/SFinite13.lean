import Gate13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

theorem finite_kernel {E : Type} [MeasurableSpace E] (κ : Kernel E ℝ)
    (h : ∀ p, IsFiniteMeasure (κ p)) : IsSFiniteKernel κ := by
  classical
  let m (p : E) := ⌈(κ p univ).toReal⌉₊
  have hm : Measurable m :=
    ((Measure.measurable_coe MeasurableSet.univ).comp κ.measurable).ennreal_toReal.nat_ceil
  have hs (n : ℕ) : MeasurableSet {p | m p = n} := hm (measurableSet_singleton n)
  let ks (n : ℕ) := Kernel.piecewise (hs n) κ 0
  refine ⟨ks,?_,?_⟩
  · intro n
    refine ⟨n,ENNReal.natCast_lt_top _,?_⟩
    intro p
    dsimp only [ks]
    rw [Kernel.piecewise_apply]
    split
    next e =>
      change m p = n at e
      rw [← e,← ENNReal.ofReal_natCast]
      have : IsFiniteMeasure (κ p) := h p
      exact (ENNReal.ofReal_toReal (measure_ne_top (κ p) univ)).symm.le.trans
        (ENNReal.ofReal_le_ofReal (Nat.le_ceil _))
    simp
  · ext p s hs'
    rw [Kernel.sum_apply' ks p hs',tsum_eq_single (m p)]
    · simp [ks,Kernel.piecewise_apply]
    intro n hn
    simp [ks,Kernel.piecewise_apply,Ne.symm hn]
