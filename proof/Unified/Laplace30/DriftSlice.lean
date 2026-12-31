import Unified.Laplace30.DriftBound

/-! The spatial integrability premise in the unweighted identity
follows from actual L¹ and L² energy of any ordinary SchemePath. -/
open MeasureTheory ProbabilityTheory Filter Set Real SheTheorem
open Unified.Local16 Unified.Local17.Physical
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30.Coarse

universe u
set_option maxHeartbeats 900000
local instance : BorelSpace State := Theory15.stateBorel

variable {α γ e K R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω} {μ : State}

def slice (a : Paths.Field Ω) (ω : Ω) (t : ℝ) (y : ℝ) := (a t.toNNReal ω y : ℝ)

theorem slice_energy (sol : SchemePath D r.scheme γ μ X a) (T : ℝ≥0) :
    ∀ᵐ t ∂(volume : Measure ℝ).restrict (Ioo 0 (T:ℝ)), ∀ᵐ ω ∂P,
      Integrable (slice a ω t) ∧ Integrable (fun y => slice a ω t y ^ 2) := by
  have h := Measurable.mono (scheme_data sol).predictable
    (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have ms : Measurable (Function.uncurry (fun p : Ω × ℝ => slice a p.1 p.2)) := by
    have mh : Measurable (fun p : (Ω × ℝ) × ℝ => ((p.1.2.toNNReal,p.1.1),p.2)) := by
      fun_prop
    exact NNReal.continuous_coe.measurable.comp (h.comp mh)
  have me : MeasurableSet {p : Ω × ℝ | Integrable (slice a p.1 p.2) ∧
      Integrable (fun y => slice a p.1 p.2 y ^ 2)} :=
    (_root_.measurableSet_integrable ms.stronglyMeasurable).inter
      (_root_.measurableSet_integrable (f := fun p : Ω × ℝ => fun y =>
        slice a p.1 p.2 y ^ 2) (ms.pow_const 2).stronglyMeasurable)
  apply (Measure.ae_ae_comm me).mp
  have he := (regularized_bounds sol (le_refl μ.mass)).1.energy.paths
  filter_upwards [he] with ω hw
  have e : (volume : Measure (ℝ × ℝ)).restrict (RegularizedBounds.strip T) =
      ((volume : Measure ℝ).restrict (Ioo 0 (T:ℝ))).prod (volume : Measure ℝ) := by
    rw [Measure.volume_eq_prod]
    change (_ : Measure (ℝ × ℝ)).restrict (Ioo (0:ℝ) (T:ℝ) ×ˢ (univ : Set ℝ)) = _
    rw [←Measure.prod_restrict,Measure.restrict_univ]
  have h₁ := (hw T).2.2
  have h₂ := (hw T).2.1.integrable_sq
  unfold IntegrableOn at h₁
  rw [e] at h₁ h₂
  exact h₁.prod_right_ae.and h₂.prod_right_ae

theorem scheme_drift_integrable (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (sol : SchemePath D r.scheme γ μ X a)
    (hK : 0 < K) (he : 0 < e) (hδ : 0 < δ) (T : ℝ≥0) (R : ℝ) :
    ∀ᵐ s ∂(volume : Measure ℝ).restrict (Ioc δ ((T:ℝ)+δ)), ∀ᵐ ω ∂P,
      Integrable (drift r.D r.ξ α γ K e R s (fun x =>
        (a ((T:ℝ)+δ-s).toNNReal ω x : ℝ))) := by
  have h := (ae_restrict_iff' measurableSet_Ioo).mp (slice_energy sol T)
  have ht := ((volume : Measure ℝ).measurePreserving_sub_left
    ((T:ℝ)+δ)).quasiMeasurePreserving.ae h
  filter_upwards [ae_restrict_of_ae ht,ae_restrict_mem measurableSet_Ioc,
    ae_restrict_of_ae (show ∀ᵐ s : ℝ, s ≠ (T:ℝ)+δ by simp [ae_iff])] with s hs hm hn
  have ho : (T:ℝ)+δ-s ∈ Ioo 0 (T:ℝ) :=
    ⟨sub_pos.mpr (lt_of_le_of_ne hm.2 hn),by linarith [hm.1]⟩
  filter_upwards [hs ho] with ω hw
  exact drift_integrable ha hg hK he (hδ.trans hm.1) r R
    ((ClockRoot.realField_meas (scheme_data sol).predictable ω).comp
      (measurable_prodMk_left (x := (T:ℝ)+δ-s)))
    (fun _ => NNReal.coe_nonneg _) hw.1 hw.2

end Unified.Laplace30.Coarse
