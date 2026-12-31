import Unified.L15Boundary.PairOriginal

/-! Minimal quantified repair, SHA-256 fa62f749932613c03a0a8a49e0dfb6bb416411f25f1c26fcd1fb28b1d3af9aef.
The old statement without uniform positivity of c is not asserted. -/

open MeasureTheory Filter Set
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive.Repair
universe u w

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}

/-- The radius constant is forced by a supplied open interval at the cut. -/
theorem supplied_radius_pos (e : FarPair.Label P F q H a K C c h)
    (hh : 0 < h) (sup : FarPair.Supplied.{w,u} e) : 0 < K := by
  obtain ⟨Ξ,mΞ,Q,pQ,W,μ,realizes⟩ := sup
  have ht : e.t ∈ Icc e.t (2:ℝ≥0) := ⟨le_rfl,e.time⟩
  obtain ⟨r,hr,he⟩ := realizes.schedule.balls e.t ht
  have hx : e.x ∈ e.J e.t := by
    rw [he]
    change |e.x - e.x| < r
    simpa using hr
  have hrad := e.rad e.t ht e.x hx
  rw [sub_self, abs_zero, add_sub_cancel_right] at hrad
  exact pos_of_mul_pos_left hrad (Real.rpow_nonneg hh.le _)

/-- A nonpositive upper constant precludes any success, even at the cut. -/
theorem zero_success_of_nonpos (e : FarPair.Label P F q H a K C c h)
    (hh : 0 < h) (hc : 0 < c) (hC : C ≤ 0) : ∀ᵐ z ∂P, e.I z = 0 := by
  have ht : e.t ∈ Icc e.t (2:ℝ≥0) := ⟨le_rfl,e.time⟩
  filter_upwards [e.ib,e.start,e.dom e.t ht,e.success e.t ht] with z hi h0 hm hs
  rcases hi with hi | hi
  · exact hi
  · have lower := hs hi
    rw [add_sub_cancel_right] at lower
    have stop : C * h^a ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hh.le a)
    exact False.elim ((mul_pos hc (Real.rpow_pos_of_pos hh H)).not_ge
      (lower.trans (hm.trans (h0.trans stop))))

set_option maxHeartbeats 1400000 in
/-- Full grid law with real upper constants and a fixed positive lower
threshold.  Uniformity is before the mesh and the probability space. -/
theorem revised_pair_moment {q H a β K C c : ℝ}
    (hq : 2 < q) (ha : 0 < a) (hH : a < H) (gap : q*H < β)
    (hc : 0 < c) :
    ∃ L h₀ : ℝ, 0 < L ∧ 0 < h₀ ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      letI : Fintype (labels h) := (finite_labels hh).fintype
      let t := fun i : labels h => i.val.1
      let x := fun i : labels h => i.val.2
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (α : ℝ), 1 < α → α ≤ 2 →
        ∀ d : labels h → FarPair.Label P F q H a K C c h,
          (∀ i, ((d i).t : ℝ) = t i) → (∀ i, (d i).x = x i) →
          (∀ i, FarPair.Supplied.{w,u} (d i)) → OneDriver d α →
          (∀ i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
            (∑ j, if distance t x i j ≤ R then (d j).w z else 0) ≤ C * R^β) →
          Integrable (fun z => (∑ i, (d i).b z * (d i).I z)^2) P ∧
          (∫ z, (∑ i, (d i).b z * (d i).I z)^2 ∂P) ≤ L := by
  by_cases good : 0 < K ∧ 0 < C
  · exact original_pair_moment.{u,w} hq ha hH gap good.1 good.2 hc
  refine ⟨1,1,zero_lt_one,zero_lt_one,?_⟩
  intro h hh hu
  letI : Fintype (labels h) := (finite_labels hh).fintype
  dsimp only
  intro Ω m P ip F fc fr α hα uα d ht hx supplied driver balls
  have zeros : ∀ᵐ z ∂P, ∀ i, (d i).I z = 0 := by
    refine ae_all_iff.mpr ?_
    intro i
    have hk := supplied_radius_pos (d i) hh (supplied i)
    exact zero_success_of_nonpos (d i) hh hc (le_of_not_gt (fun hp => good ⟨hk,hp⟩))
  have eq : (fun z => (∑ i, (d i).b z * (d i).I z)^2) =ᵐ[P]
      (fun _ => (0:ℝ)) := by
    filter_upwards [zeros] with z hz
    simp [hz]
  refine ⟨(integrable_const (μ := P) (0:ℝ)).congr eq.symm,?_⟩
  rw [integral_congr_ae eq]
  simp

set_option maxHeartbeats 1400000 in
/-- Expectation-only conclusion with the positive common threshold retained. -/
theorem revised_expectation {q H a β K C c : ℝ}
    (hq : 2 < q) (ha : 0 < a) (hH : a < H) (gap : q*H < β)
    (hc : 0 < c) :
    ∃ L h₀ : ℝ, 0 < L ∧ 0 < h₀ ∧ ∀ (h : ℝ) (hh : 0 < h), h ≤ h₀ →
      letI : Fintype (labels h) := (finite_labels hh).fintype
      let t := fun i : labels h => i.val.1
      let x := fun i : labels h => i.val.2
      ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        (α : ℝ), 1 < α → α ≤ 2 →
        ∀ d : labels h → FarPair.Label P F q H a K C c h,
          (∀ i, ((d i).t : ℝ) = t i) → (∀ i, (d i).x = x i) →
          (∀ i, FarPair.Supplied.{w,u} (d i)) → OneDriver d α →
          (∀ i R, Real.sqrt h ≤ R → R ≤ 2 → ∀ᵐ z ∂P,
            (∑ j, if distance t x i j ≤ R then (d j).w z else 0) ≤ C * R^β) →
          (∫ z, (∑ i, (d i).b z * (d i).I z)^2 ∂P) ≤ L := by
  obtain ⟨L,s,hL,hs,bound⟩ :=
    revised_pair_moment.{u,w} (K := K) (C := C) hq ha hH gap hc
  refine ⟨L,s,hL,hs,?_⟩
  intro h hh hu
  letI : Fintype (labels h) := (finite_labels hh).fintype
  dsimp only
  intro Ω m P ip F fc fr α hα uα d ht hx supplied driver balls
  exact (bound h hh hu α hα uα d ht hx supplied driver balls).2

end SHEUnified.PairFive.Repair
