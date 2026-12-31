import Unified.BridgeCauchy
open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable
variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {g : Ω × Point → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]

variable {D : MarkedPRM a P F} {I J : ℝ≥0 → Ω → ℝ}

theorem Localization.cost_finite (L : Localization a P F g) : LocalCost a P g := by
  intro T
  filter_upwards [L.finite_on_horizon T] with ω hω
  exact lt_of_le_of_lt (lintegral_mono (fun p => min_le_left ..)) hω

theorem IsIntegral.localized_eq (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (h : MarkedPredictable F g) (L : Localization a P F g) (t : ℝ≥0) :
    I t =ᵐ[P] D.localized h L t :=
  D.value_agrees h L (canonical h a) ((D.canonical_iff g I).mpr hi) t

theorem IsIntegral.of_approx {u : ℕ → Ω × Point → ℝ}
    (hi : D.Converges u I) (hg : LocalCost a P g) (h : MarkedPredictable F g)
    (hu : Approx a F g u) : IsIntegral D (fun ω p => g (ω,p)) I :=
  (D.approx_iff hg h hu I).mp hi

theorem IsIntegral.independent (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (hg : LocalCost a P g) (h : MarkedPredictable F g)
    (W : ℕ → Window a) (hw : ∀ p, ∀ᶠ n in atTop, p ∈ (W n).carrier)
    (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (hl : Tendsto b atTop atTop) :
    D.Converges (trunc W b g) I ∧
      (∀ J, D.Converges (trunc W b g) J → ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω) :=
  ⟨(D.approx_iff hg h (trunc_approx h W hw b hb hl) I).mpr hi,
    fun _ hj => hi.unique ((D.approx_iff hg h (trunc_approx h W hw b hb hl) _).mp hj)⟩

namespace MarkedPRM
variable [F.IsComplete P] (D : MarkedPRM a P F) (hg : LocalCost a P g) (h : MarkedPredictable F g)

def integral := (D.exists_integral hg h).choose

theorem integral_adapted : Adapted F (D.integral hg h) :=
  (D.exists_integral hg h).choose_spec.1

theorem integral_joint : Measurable (Function.uncurry (D.integral hg h)) :=
  (D.exists_integral hg h).choose_spec.2.1

theorem integral_cadlag (ω : Ω) : IsCadlag (fun t => D.integral hg h t ω) :=
  (D.exists_integral hg h).choose_spec.2.2.1 ω

theorem integral_spec : IsIntegral D (fun ω p => g (ω,p)) (D.integral hg h) :=
  (D.exists_integral hg h).choose_spec.2.2.2.1

end MarkedPRM

theorem IsIntegral.localized_unique [F.IsComplete P]
    (hi : IsIntegral D (fun ω p => g (ω,p)) I)
    (h : MarkedPredictable F g) (L : Localization a P F g)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => J t ω))
    (he : ∀ t, J t =ᵐ[P] D.localized h L t) :
    ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω := by
  have hx := D.integral_spec L.cost_finite h
  have hy := cadlag_indistinguishable
    (ae_of_all P (D.integral_cadlag L.cost_finite h)) hc
    (fun t => (hx.localized_eq h L t).trans (he t).symm)
  filter_upwards [hi.unique hx,hy] with ω hω kω t
  exact (hω t).trans (kω t)

theorem IsIntegral.congr_path {H : Ω → Point → ℝ} (hi : IsIntegral D H I)
    (he : ∀ᵐ ω ∂P, ∀ t, I t ω = J t ω) : IsIntegral D H J := by
  intro T ε hε
  apply (hi T ε hε).congr'
  filter_upwards with n
  apply measure_congr
  filter_upwards [he] with ω hw
  simp only [mem_ofPred_eq,hw]

end Unified.Stable
