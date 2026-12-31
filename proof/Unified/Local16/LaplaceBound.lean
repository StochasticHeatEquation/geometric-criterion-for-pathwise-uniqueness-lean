import Unified.Local16.StoppedMass
import Unified.ResolvePoisson

/-! A one-sided bound on the compensated integral suffices for a true
Laplace martingale and the conditional normalization at time zero. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {I : ℝ≥0 → Ω → ℝ} {g : Ω × Point → ℝ} {C : ℝ}
  [F.IsComplete P] [F.IsRightContinuous]

theorem bounded_laplace (hi : Compensated D g I) (hn : ∀ z, 0 ≤ g z)
    (hb : ∀ᵐ ω ∂P, ∀ t, -I t ω ≤ C) :
    Martingale (Laplace.density a g I) F P ∧
    ∀ t (B : Set Ω), MeasurableSet[F 0] B →
      (∫ ω in B, Laplace.density a g I t ω ∂P) = P.real B := by
  let Z := Laplace.density a g I
  let V := fun n t ω => Z (min (costStop a g n ω) t) ω
  have hm (n) : Martingale (V n) F P := (hi.laplace_costStop hn n).1
  have h : ∀ᵐ ω ∂P, ∀ t, ‖Z t ω‖ ≤ Real.exp C := by
    filter_upwards [hb] with ω hw t
    unfold Z Laplace.density
    rw [Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
    exact (sub_le_self _ (integral_nonneg fun _ => psi_nonneg _)).trans (hw t)
  have ha : Adapted F Z := hi.laplace_adapted
  have hi' (t) : Integrable (Z t) P :=
    (integrable_const (Real.exp C)).mono' ((ha t).mono (F.le t) le_rfl).aestronglyMeasurable
      (h.mono fun _ hw => hw t)
  have hl (t) (B : Set Ω) : Tendsto (fun n => ∫ ω in B, V n t ω ∂P) atTop
      (𝓝 (∫ ω in B, Z t ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => Real.exp C)
      (fun n => ((hm n).integrable t).integrableOn.1) (integrable_const _)
      (fun n => ae_restrict_of_ae (h.mono fun _ hw => hw _)) (ae_restrict_of_ae ?_)
    filter_upwards [cost_cover hi t] with ω hw
    exact tendsto_const_nhds.congr' (hw.mono fun n hn => by simp [V,min_eq_right hn])
  refine ⟨⟨fun t => (ha t).stronglyMeasurable,?_⟩,?_⟩
  · intro s t hst
    refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (hi' t)
      (fun _ _ _ => (hi' s).integrableOn) ?_ (ha s).aestronglyMeasurable).symm
    intro B hB _
    exact tendsto_nhds_unique_of_eventuallyEq (hl s B) (hl t B)
      (Eventually.of_forall fun n => (hm n).setIntegral_eq hst hB)
  · intro t B hB
    exact tendsto_nhds_unique_of_eventuallyEq (hl t B) tendsto_const_nhds
      (Eventually.of_forall fun n => (hi.laplace_costStop hn n).2 t B hB)

end Unified.Local16
