import L43L17.Stopped
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}


theorem local_of_martingale (hs : s ≤ v) (hm : Martingale
    (fun t : Icc s v => I t.val) (interval F s v) P) : LocalOn P F s v I := by
  refine ⟨fun _ _ => (v : WithTop ℝ≥0),monotone_const,
    fun _ => isStoppingTime_const F v,fun _ _ => WithTop.coe_le_coe.mpr hs,
    ae_of_all _ fun _ => Eventually.of_forall fun _ => le_rfl,fun n => ?_⟩
  have e : (fun t : Icc s v => stoppedProcess I (fun _ => (v : WithTop ℝ≥0)) t.val) =
      fun t : Icc s v => I t.val := by
    funext t z
    exact stoppedProcess_eq_of_le (WithTop.coe_le_coe.mpr t.property.2)
  rw [e]
  exact hm

theorem local_of_version {M : ℝ≥0 → Ω → ℝ} (hs : s ≤ v)
    (hm : Martingale (fun t : Icc s v => M t.val) (interval F s v) P)
    (hi : ∀ r ∈ Icc s v, Measurable[F r] (I r))
    (he : ∀ r ∈ Icc s v, M r =ᵐ[P] I r) : LocalOn P F s v I :=
  local_of_martingale hs (hm.congr (fun t => (hi _ t.property).stronglyMeasurable)
    (fun t => he _ t.property))

end DS5.RealRows.Same43
