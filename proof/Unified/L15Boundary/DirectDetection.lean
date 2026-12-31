import Unified.L15Boundary.CutLabel

/-! Uniform h and moment thresholds. Select c₁ first. C₁, the sign, the
regularization, the label dynamics and the law can be chosen afterwards. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified.PairFive.Repair
universe u w

set_option maxHeartbeats 2100000 in
theorem detection_moment {q H a β K A D c₁ : ℝ}
    (hq : 2 < q) (ha : 0 < a) (hH : a < H) (gap : q*H < β)
    (hk : 0 < K) (hc : 0 < c₁) :
    ∃ L h₀ : ℝ, 0 < L ∧ 0 < h₀ ∧ h₀ ≤ 1/8 ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      letI : Fintype (labels h) := (finite_labels hh).fintype
      let t := fun i : labels h => i.val.1
      let x := fun i : labels h => i.val.2
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (α : ℝ), 1 < α → α ≤ 2 →
        ∀ (C₁ : ℝ) (d : labels h → Trial P F q H a K A h),
          (∀ i, ((d i).t : ℝ) = t i) → (∀ i, (d i).x = x i) →
          (∀ i, ∃ Ξ : Type w, (d i).KilledAt Ξ) →
          ∀ me : ∀ i, MeasurableSet ((d i).success c₁ C₁),
          OneDriver (fun i => (d i).label D hq hk hh (me i)) α →
          (∀ i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
            (∑ j, if distance t x i j ≤ R then (d j).w z else 0) ≤ D * R^β) →
          Integrable (fun z => (∑ i, (d i).w z / h^a * (d i).hit c₁ C₁ z)^2) P ∧
          (∫ z, (∑ i, (d i).w z / h^a * (d i).hit c₁ C₁ z)^2 ∂P) ≤ L := by
  obtain ⟨L,s,hL,hs,estimate⟩ := revised_pair_moment.{u,w}
    (K := K) (C := cap D A (terminalCost c₁ H)) hq ha hH gap hc
  refine ⟨L,min s (1/8),hL,lt_min hs (by norm_num),min_le_right ..,?_⟩
  intro h hh hu
  letI : Fintype (labels h) := (finite_labels hh).fintype
  dsimp only
  intro Ω m P ip F fc fr α hα uα C₁ d ht hx killed me driver pack
  refine estimate h hh (le_min_iff.mp hu).1 α hα uα
    (fun i => (d i).label D hq hk hh (me i)) ht hx
    (fun i => (d i).supplied D hq hk hh hc (ha.trans hH) (me i) (killed i)) driver ?_
  intro i R hR ur
  filter_upwards [pack i R hR ur] with z hz
  exact hz.trans (mul_le_mul_of_nonneg_right (cap_bounds D A (terminalCost c₁ H)).2.1
    (Real.rpow_nonneg ((Real.sqrt_nonneg h).trans hR) β))

end SHEUnified.PairFive.Repair
