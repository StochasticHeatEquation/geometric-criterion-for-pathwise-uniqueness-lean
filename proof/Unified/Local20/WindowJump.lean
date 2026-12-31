import Unified.Local20.WindowAtom
import Unified.MildStableRisk

/-! Actual stopped convolutions on the original stable noise, tested
against the adjoint dilation of each coordinate. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open Unified.Stable
open scoped Unified.Conv InnerProductSpace
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {M N : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}

omit m in
theorem slice_scale (hh : 0 < h) (bal : k*(a.val-a.val*γ) = (3-a.val)/2) (b : Hilbert) :
    back a h x (markedSlice (fun ω s y =>
      ⟪b,driver (powerDiff γ (zoom u h k τ x) (zoom v h k τ x)) s ω y⟫_ℝ) 0 1 univ) =
    markedSlice (fun ω s y => ⟪(dilation hh k x).adjoint b,
        Conv.integrand h γ (Shift.density τ u) s ω y⟫_ℝ) 0 h univ -
    markedSlice (fun ω s y => ⟪(dilation hh k x).adjoint b,
        Conv.integrand h γ (Shift.density τ v) s ω y⟫_ℝ) 0 h univ := by
  funext z
  have ht : rescale a h x z.2 ∈ (univ ∩ Prod.fst ⁻¹' Ioc 0 1) ↔ z.2.1 ∈ Ioc 0 h := by
    simp [rescale,div_le_iff₀ hh,lt_div_iff₀ hh]
  by_cases hz : z.2.1 ∈ Ioc 0 h
  · have hw : z.2 ∈ (univ ∩ Prod.fst ⁻¹' Ioc 0 h) := ⟨mem_univ _,hz⟩
    simp only [back,markedSlice,Pi.sub_apply,indicator_of_mem (ht.mpr hz),indicator_of_mem hw]
    simp only [rescale,Prod.map]
    have hp := mark_unit_pos a hh
    rw [driver_scale hh k x bal,real_inner_smul_right,map_sub,inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
    by_cases hy : 0 ≤ z.2.2.2
    · rw [max_eq_left (div_nonneg hy hp.le),max_eq_left hy]
      field_simp
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg (le_of_not_ge hy) hp.le),
        max_eq_right (le_of_not_ge hy)]
      simp
  · have hw : z.2 ∉ (univ ∩ Prod.fst ⁻¹' Ioc 0 h) := fun hv => hz hv.2
    simp only [back,markedSlice,Pi.sub_apply,indicator_of_notMem (mt ht.mp hz),
      indicator_of_notMem hw,sub_zero]

theorem jump_scale (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v) (hτ : Stopped F τ) (hh : 0 < h)
    (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (jx : Tail.Jump Conv.basis (Shift.randomPRM D hτ)
      (Conv.integrand h γ (Shift.density τ u)) 0 h univ M)
    (jy : Tail.Jump Conv.basis (Shift.randomPRM D hτ)
      (Conv.integrand h γ (Shift.density τ v)) 0 h univ N)
    (hf : ∀ᵐ ω ∂P, Tail.clock a.val 0 1
      (driver (powerDiff γ (zoom u h k τ x) (zoom v h k τ x))) ω ≠ ∞)
    (j : Tail.Jump e (unitPRM D hτ hh x)
      (driver (powerDiff γ (zoom u h k τ x) (zoom v h k τ x))) 0 1 univ L) :
    ∀ᵐ ω ∂P, ∀ t, dilation hh k x (M t ω - N t ω) = L (t/h) ω := by
  have hx := ((Shift.jump_of_solution px).restart hτ).conv_clock h
  have hy := ((Shift.jump_of_solution py).restart hτ).conv_clock h
  have p := Conv.integrand_pred (Shift.field hτ px.paths.predictable) h γ
  have q := Conv.integrand_pred (Shift.field hτ py.paths.predictable) h γ
  have r := driver_pred (power_pred (zoom_pred hτ hh px.paths.predictable k x)
    (zoom_pred hτ hh py.paths.predictable k x) γ)
  have hc (i : ι) : ∀ᵐ ω ∂P, ∀ t,
      ⟪e i,dilation hh k x (M t ω - N t ω)⟫_ℝ = ⟪e i,L (t/h) ω⟫_ℝ := by
    have hm := jx.scalarize p MeasurableSet.univ hx ((dilation hh k x).adjoint (e i))
    have hn := jy.scalarize q MeasurableSet.univ hy ((dilation hh k x).adjoint (e i))
    have hk := j.scalarize r MeasurableSet.univ hf (e i)
    have hs := hm.sub hn
    rw [← slice_scale hh bal] at hs
    filter_upwards [compensated_scale hh hs hk] with ω hw t
    rw [← ContinuousLinearMap.adjoint_inner_left,inner_sub_right]
    exact hw t
  filter_upwards [ae_all_iff.mpr hc] with ω hw t
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i t

end Unified.Local20.Window

#check Unified.Local20.Window.jump_scale
#print axioms Unified.Local20.Window.slice_scale
#print axioms Unified.Local20.Window.jump_scale
