import CMMomentRead

/-! Terminal diagnostics from the audited estimate for a genuine equation
on the normalized interval. The condition on its source support permits
the closed normalized rectangle and atoms at time one. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal Unified.Conv
open SHEUnified.Group11 SHEUnified.Group11.Source
open Unified.Mild Unified.Gaussian Unified.Conv Unified.Stable
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {q γ : ℝ} {S : Kernel Ω Z} {X : Paths.Process Ω}
    {u : Paths.Field Ω} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}


variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {α : Stable.Index} {D : MarkedPRM α P F}

theorem jump_source_statistics (h : Moment.Data P F α.val γ q 1 S X u H J M)
    (hg : 1/α.val ≤ γ) (hg' : γ < 1) (hq : α.val*γ < q) (hqa : q < α.val)
    (j : Compensated D (markedSlice (fun ω s y => H s ω y) 0 1 univ) J)
    (k : Tail.Jump basis D (Pair.heat 1 H) 0 1 univ M)
    (weak : ∀ {r : ℝ≥0}, r ≤ 1 → ∀ {φ}, IsTest φ →
      ∃ I, Compensated D (marked H 1 (block 0 r φ)) I ∧
        ∀ᵐ ω ∂P, IntegrableOn (drift X φ ω) (Ioc (0:ℝ) (r:ℝ)) volume ∧
          pair (X r ω) φ = 1/2 * (∫ x in Ioc (0:ℝ) (r:ℝ), drift X φ ω x)
            + (I 1 ω + ∫ z, block 0 r φ z ∂S ω))
    (hs : supportedBox P S) :
    sourceDiagnostics P F S X (Pair.price 1 α.val γ q (Pair.jumpK α q)) q := by
  have ha := zero_lt_one.trans α.property.1
  have hq' : 1 ≤ q := le_trans (by rw [mul_comm]; exact (div_le_iff₀ ha).mp hg) hq.le
  exact from_moments (zero_le_one.trans hq') hs
    (Moment.jump (D:=D) h hg hg' hq hqa j k weak)

end DotCM.Mix
#check @DotCM.Mix.jump_source_statistics
#print axioms DotCM.Mix.jump_source_statistics
