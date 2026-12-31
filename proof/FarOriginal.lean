import FarFinite
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

open Unified.Stable SheTheorem
universe u w
def ClockPair [F.IsComplete P] [F.IsRightContinuous]
    (e f : Label P F q H a K C c h) (α : ℝ) : Prop :=
  (α = 2 ∧ ∃ W : WhiteNoise P F, OnWalsh e W ∧ OnWalsh f W) ∨
  ∃ (i : Index) (_ : i.val = α) (D : MarkedPRM i P F), OnStable e D ∧ OnStable f D

theorem original_far_rectangle_pair {q H a K C c : ℝ}
    (hq : 2 < q) (ha : 0 < a) (haH : a < H)
    (hk : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ D h₀ : ℝ, 0 < D ∧ 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h ≤ h₀ →
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (e f : Label P F q H a K C c h), Supplied.{w,u} e → Supplied.{w,u} f → e.t ≤ f.t → ∀ α : ℝ, 1 < α → α ≤ 2 → ClockPair e f α →
        (h^a)^(1/(q*H)) < dist e f →
        (∫ z, e.b z * f.b z * e.I z * f.I z ∂P) ≤
          D * (R e f)^(-(q*H)) * ∫ z, e.b z * f.w z * e.M 2 z ∂P := by
  obtain ⟨D,h₀,hd,hh,bound⟩ := actual_far_rectangle_pair.{u,w} hq ha haH hk hC hc
  refine ⟨D,h₀,hd,hh,?_⟩
  intro h hl hu Ω m P p F fc fr e f he hf ht α _ _ hs hfar
  refine bound h hl hu e f he hf ht ?_ hfar
  rcases hs with ⟨_,W,l,r⟩|⟨i,_,N,l,r⟩
  · exact Or.inl ⟨W,walshFinite e l,walshFinite f r⟩
  · exact Or.inr ⟨i,N,stableFinite e l,stableFinite f r⟩

#check original_far_rectangle_pair
#print axioms original_far_rectangle_pair
end FarPair
