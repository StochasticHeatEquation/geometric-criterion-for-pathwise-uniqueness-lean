import Unified.L15Boundary.PhysicalWalsh

/-! V8 grid moment with physical √2 W and marked α-stable drivers.
The constants do not depend on the mesh, probability space, or labels. -/
open MeasureTheory Filter Set Group06.Disjoint SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive.Physical
universe u w v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h α β : ℝ}

set_option maxHeartbeats 2200000 in
theorem v8_pair_moment {q H a β K C c : ℝ}
    (hq : 2 < q) (ha : 0 < a) (hH : a < H) (gap : q*H < β)
    (hK : 0 < K) (hC : 0 < C) (hc : 0 < c) :
    ∃ L h₀ : ℝ, 0 < L ∧ 0 < h₀ ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      letI : Fintype (labels h) := (finite_labels hh).fintype
      let t := fun i : labels h => i.val.1
      let x := fun i : labels h => i.val.2
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (α : ℝ), 1 < α → α ≤ 2 →
        ∀ d : labels h → FarPair.Label P F q H a K C c h,
          (∀ i, ((d i).t : ℝ) = t i) → (∀ i, (d i).x = x i) →
          (∀ i, FarPair.Supplied.{w,u} (d i)) → Common d α →
          (∀ i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
            (∑ j, if distance t x i j ≤ R then (d j).w z else 0) ≤ C * R^β) →
          Integrable (fun z => (∑ i, (d i).b z * (d i).I z)^2) P ∧
          (∫ z, (∑ i, (d i).b z * (d i).I z)^2 ∂P) ≤ L := by
  obtain ⟨L₁,s₁,hL₁,hs₁,white⟩ := original_pair_moment.{u,w}
    hq ha hH gap hK hC (mul_pos unit_pos hc)
  obtain ⟨L₂,s₂,hL₂,hs₂,mark⟩ := original_pair_moment.{u,w} hq ha hH gap hK hC hc
  refine ⟨max L₁ L₂,min s₁ s₂,hL₁.trans_le (le_max_left ..),lt_min hs₁ hs₂,?_⟩
  intro h hh hu
  letI : Fintype (labels h) := (finite_labels hh).fintype
  dsimp only
  intro Ω m P ip F fc fr α hα uα d ht hx supplied driver balls
  rcases driver with ⟨e,W,tests⟩ | ⟨j,e,N,tests⟩
  · have bound := white h hh (le_min_iff.mp hu).1 α hα uα
      (fun i => inWalshUnits (d i)) ht hx (fun i => supplied_in_units (supplied i))
      (Or.inl ⟨e,W,fun i => (tests i).toWalsh⟩) balls
    exact ⟨bound.1,bound.2.trans (le_max_left ..)⟩
  · have bound := mark h hh (le_min_iff.mp hu).2 α hα uα d ht hx supplied
      (Or.inr ⟨j,e,N,tests⟩) balls
    exact ⟨bound.1,bound.2.trans (le_max_right ..)⟩

end SHEUnified.PairFive.Physical
