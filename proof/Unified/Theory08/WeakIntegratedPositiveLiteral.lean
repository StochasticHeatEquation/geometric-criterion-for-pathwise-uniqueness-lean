import Unified.Theory08.WeakIntegratedPositive

/-! Remove the choice of a jointly measurable representative from the
displayed integral. The transfer takes place only on s > 400 h. -/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open scoped Topology NNReal ENNReal
namespace Unified.Theory08

set_option maxHeartbeats 1600000
set_option maxRecDepth 3000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : ℕ → ℝ → ℝ → Ω → ℝ}
    {α γ k ρ a b C ε K : ℝ} {n : ℕ}

open CriticalGeometry.DF5 CriticalGeometry.L40
open SHEUnified.Group12 (PaperWitness)
open Unified.Local17.Physical (Law powerIndex white_actual_law jump_actual_law)
open SHEClosed.Actual.Regularity
open SHEClosed.Joint (scaling)
variable {H : Law} {G : Measure ℝ → ℝ}

theorem IntegratedPositiveError.literal
    (res : IntegratedPositiveError P F X Y u v k ρ) (ha : 0 < a) (ab : a < b) :
    (∀ n, 400*scale n < a →
      IntegrableOn (spatialError P (sectionError P F X Y u v k) n) (Icc a b)) ∧
    (fun n : ℕ => ∫ s in Icc a b, ∫ x : ℝ,
      Real.exp (-Real.sqrt (1+x^2)) *
        ∫ ω, max (P[rawError X Y u v s (((402:ℝ)⁻¹)^n) k x |
              F (s-400*((402:ℝ)⁻¹)^n).toNNReal] ω) 0 ∂P)
      =o[atTop] (fun n : ℕ => (((402:ℝ)⁻¹)^n)^ρ) := by
  obtain ⟨E,ei⟩ := res.1
  have small : Small P E ρ := fun l r hl hlr =>
    ⟨(res.2 E ei l r hl hlr).2.1,(res.2 E ei l r hl hlr).2.2.1⟩
  have sec := (small_iff_section ei).mp small
  constructor
  · intro n cut
    have sub : Icc a b ⊆ Ioi (400*scale n) := fun _ hs => cut.trans_le hs.1
    exact (res.2 E ei a b ha ab).1 n cut |>.congr_fun_ae
      (ae_restrict_of_ae_restrict_of_subset sub (section_spatial ei n))
  · change (fun n => ∫ s in Icc a b, spatialError P (sectionError P F X Y u v k) n s)
      =o[atTop] (fun n => scale n^ρ)
    exact Asymptotics.isLittleO_of_tendsto
      (fun n e => ((Real.rpow_pos_of_pos (scalePos n) ρ).ne' e).elim) (sec a b ha ab).2

variable [F.IsRightContinuous] [F.IsComplete P]

theorem white_integrated_error_literal {W : WhiteNoise P F}
    (q : PaperWitness.{z} 2 γ H ρ Φ G) (hm : μ ≠ 0)
    (sx : Gaussian.WeakSolution W γ μ X u) (sy : Gaussian.WeakSolution W γ μ Y v)
    (ha : 0 < a) (ab : a < b) :
    (fun n : ℕ => ∫ s in Icc a b, ∫ x : ℝ,
      Real.exp (-Real.sqrt (1+x^2)) *
        ∫ ω, max (P[rawError X Y u v s (((402:ℝ)⁻¹)^n) (scaling 2 γ) x |
              F (s-400*((402:ℝ)⁻¹)^n).toNNReal] ω) 0 ∂P)
      =o[atTop] (fun n : ℕ => (((402:ℝ)⁻¹)^n)^ρ) :=
  ((white_weak_integrated_positive_error q hm sx sy).literal ha ab).2

theorem jump_integrated_error_literal {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    (q : PaperWitness.{z} δ.val γ H ρ Φ G) (hm : μ ≠ 0)
    (sx : Stable.LocalWeakSolution N γ μ X u) (sy : Stable.LocalWeakSolution N γ μ Y v)
    (ha : 0 < a) (ab : a < b) :
    (fun n : ℕ => ∫ s in Icc a b, ∫ x : ℝ,
      Real.exp (-Real.sqrt (1+x^2)) *
        ∫ ω, max (P[rawError X Y u v s (((402:ℝ)⁻¹)^n) (scaling δ.val γ) x |
              F (s-400*((402:ℝ)⁻¹)^n).toNNReal] ω) 0 ∂P)
      =o[atTop] (fun n : ℕ => (((402:ℝ)⁻¹)^n)^ρ) :=
  ((jump_weak_integrated_positive_error q hm sx sy).literal ha ab).2

end Unified.Theory08
