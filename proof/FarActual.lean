import FarSurvival
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

universe u w

def Supplied (e : Label P F q H a K C c h) : Prop :=
  ∃ (Ξ : Type w) (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
    (W : ℝ≥0 → Ξ → ℝ) (μ : ℝ≥0 → Ω → FiniteMeasure ℝ), Realizes e Q W μ

theorem actual_far_rectangle_pair {q H a K C c : ℝ}
    (hq : 2 < q) (ha : 0 < a) (haH : a < H)
    (hk : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ D h₀ : ℝ, 0 < D ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (e f : Label P F q H a K C c h), Supplied.{w,u} e → Supplied.{w,u} f → e.t ≤ f.t → Shared e f →
        (h^a)^(1/(q*H)) < dist e f →
        (∫ z, e.b z * f.b z * e.I z * f.I z ∂P) ≤
          D * (R e f)^(-(q*H)) * ∫ z, e.b z * f.w z * e.M 2 z ∂P := by
  obtain ⟨D,h₀,hd,hh,bound⟩ := far_rectangle_pair.{u} hq ha haH hk hC hc
  refine ⟨D,h₀,hd,hh,?_⟩
  intro h hl hu Ω m P p F fc fr e f _ _ ht hs hfar
  exact bound h hl hu e f ht hs hfar

#check actual_far_rectangle_pair
#print axioms actual_far_rectangle_pair
end FarPair
