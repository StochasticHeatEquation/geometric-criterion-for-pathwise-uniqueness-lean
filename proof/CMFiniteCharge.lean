import CMUneditedWhite
import CMUneditedMark

/-! Separate the source integrability from the difference equation.
The latter only takes the path, density, amplitude and stochastic identities. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

open SHEUnified.Group11.Source (Z)
open SHEUnified.Group11

structure FiniteCharge (P : Measure Ω) (S : Kernel Ω Z) (q : ℝ) : Prop where
  finite : ∀ᵐ ω ∂P, IsFiniteMeasure (S ω)
  moment : (∫⁻ ω, S ω univ ^ q ∂P) < ∞

omit [IsProbabilityMeasure P] in
theorem finite_of_cost {S : Kernel Ω Z} {g : Ω → ℝ} (hq : 0 ≤ q)
    (hf : ∀ᵐ ω ∂P, S ω univ ≠ ∞) (ig : Integrable g P)
    (hb : ∀ᵐ ω ∂P, (S ω univ).toReal ^ q ≤ g ω) : FiniteCharge P S q := by
  refine ⟨hf.mono fun _ h => ⟨h.lt_top⟩,?_⟩
  apply lt_of_le_of_lt _ ig.hasFiniteIntegral
  apply lintegral_mono_ae
  filter_upwards [hf,hb] with ω h₁ h₂
  rw [ENNReal.toReal_rpow] at h₂
  have h := ENNReal.rpow_ne_top_of_nonneg hq h₁
  rw [Real.eNorm_eq_ofReal_abs,← ENNReal.ofReal_toReal h]
  exact ENNReal.ofReal_le_ofReal (h₂.trans (le_abs_self _))

structure DifferenceEq (P : Measure Ω) (F : Filtration ℝ≥0 m) (a γ : ℝ) (T : ℝ≥0)
    (S : Kernel Ω Z) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (H : ℝ≥0 → Ω → ℝ → ℝ) (J : ℝ≥0 → Ω → ℝ) (M : ℝ≥0 → Ω → Conv.Space) : Prop where
  adapted : Adapted F X
  cadlag : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)
  zero : ∀ᵐ ω ∂P, X 0 ω = 0
  pred : Paths.PredictableField F.predictable u
  left : ∀ᵐ p ∂P.prod (volume.restrict (Ioc (0:ℝ) T)),
    FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) p.2.toNNReal) =
      Paths.densityMeasure (u p.2.toNNReal p.1)
  amplitude : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioc (0:ℝ) T),
    ∀ᵐ y ∂volume, |H s.toNNReal ω y| ≤ (u s.toNNReal ω y : ℝ)^γ
  coeff : Tail.Pred F H
  clock : ∀ᵐ ω ∂P, Tail.clock a 0 T H ω ≠ ∞
  mass : ∀ t ≤ T, ∀ᵐ ω ∂P,
    ((X t ω).mass : ℝ) = J t ω + (S ω).real (Prod.fst ⁻¹' Ioc 0 t)
  mild : ∀ᵐ ω ∂P, ∀ᵐ z ∂Local17.Short.strip 0 T,
    (u z.1.toNNReal ω z.2 : ℝ) = (M T ω + Source.Moment.input S T ω : Conv.Space) z

omit [IsProbabilityMeasure P] in
theorem complete_moment {X : Paths.Process Ω} {u : Paths.Field Ω} {S : Kernel Ω Z} {T : ℝ≥0}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ} {M : ℝ≥0 → Ω → Conv.Space}
    (d : DifferenceEq P F α γ T S X u H J M) (hf : FiniteCharge P S q) :
    Source.Moment.Data P F α γ q T S X u H J M :=
  ⟨d.adapted,d.cadlag,d.zero,d.pred,d.left,d.amplitude,d.coeff,d.clock,
    hf.finite,hf.moment,d.mass,d.mild⟩

end DotCM.Mix
#check @DotCM.Mix.finite_of_cost
#print axioms DotCM.Mix.finite_of_cost
#check @DotCM.Mix.complete_moment
#print axioms DotCM.Mix.complete_moment
