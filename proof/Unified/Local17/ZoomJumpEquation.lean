import Unified.Local17.ZoomJumpPaths

/-! Scale arbitrary stable test fields, then apply to the original
compactly supported spatial test. No truncation of time or mark sizes. -/
open MeasureTheory ProbabilityTheory SheTheorem Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local17.Zoom.Jump
open Unified.Stable Filter Topology

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0}


open Physical (FM focus powerIndex)
open Gaussian
variable {a : Index} {γ : ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω} {ν : FM}

theorem balance (a : Index) (hg : γ < 1) :
    powerIndex a.val γ * γ + 3/(2*a.val) = powerIndex a.val γ + 1/2 := by
  have ha := zero_lt_one.trans a.property.1
  have b := Rescale.scalingBalance ha hg
  have m : (2*a.val) * (3/(2*a.val)) = 3 := mul_div_cancel₀ _ (by positivity)
  apply mul_left_cancel₀ (show 2*a.val ≠ 0 by positivity)
  linarith

theorem multiplier (hT : 0 < T) (a : Index) (hg : γ < 1) :
    let k := powerIndex a.val γ
    ((T:ℝ)^(-k))^γ * (T:ℝ)^(-(3/(2*a.val))) = (T:ℝ)^(-k-1/2) := by
  intro k
  have ht := NNReal.coe_pos.mpr hT
  rw [← Real.rpow_mul ht.le,← Real.rpow_add ht]
  congr 1
  dsimp only [k]
  linarith [balance a hg]

omit m in
theorem marked (hT : 0 < T) (a : Index) (hg : γ < 1) (x : ℝ)
    (u : Paths.Field Ω) {b : ℝ} {f g : ℝ≥0 × ℝ → ℝ}
    (e : ∀ t y, g (t/T,(y-x)/Real.sqrt T) = b * f (t,y)) :
    let k := powerIndex a.val γ
    back a T x (timeMarkField γ (field T k x u) g) =
      fun z => ((T:ℝ)^(-k-1/2) * b) * timeMarkField γ u f z := by
  intro k
  funext ⟨w,t,y,r⟩
  have hs := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hT)
  have hm : max (r/markUnit a T) 0 = (T:ℝ)^(-(3/(2*a.val))) * max r 0 := by
    rw [mark_factor a hT,mul_max_of_nonneg _ _ (by positivity),mul_zero]
  simp only [back,rescale,Prod.map_apply,timeMarkField,e,field_coe hT,mul_div_cancel₀ _ hT.ne',
    mul_div_cancel₀ _ hs.ne',add_sub_cancel,hm,
    Real.mul_rpow (Real.rpow_nonneg (NNReal.coe_nonneg _) _) (NNReal.coe_nonneg _)]
  have c : ((T:ℝ)^(-k))^γ * (T:ℝ)^(-(3/(2*a.val))) = (T:ℝ)^(-k-1/2) :=
    multiplier hT a hg
  rw [← c]
  ring

omit m in
theorem spatial_marked (hT : 0 < T) (a : Index) (hg : γ < 1) (x : ℝ)
    (u : Paths.Field Ω) (f : ℝ → ℝ) :
    let k := powerIndex a.val γ
    back a T x (fun z => markField γ (field T k x u) f z.1 z.2) =
      fun z => (T:ℝ)^(-k-1/2) * markField γ u (pullTest T x f) z.1 z.2 := by
  have h := marked hT a hg x u (b:=1) (g:=fun q => f q.2)
    (f:=fun q => pullTest T x f q.2) (fun _ _ => by simp [pullTest,div_eq_inv_mul])
  simpa only [mul_one] using! h

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}

theorem local_weak (hT : 0 < T) (x : ℝ) (sol : LocalWeakSolution D γ ν X u) :
    let k := powerIndex a.val γ
    LocalWeakSolution (scaledPRM D hT x) γ (focus T k x ν)
      (process T k x X) (field T k x u) := by
  intro k
  have p := paths hT k x (SHEClosed.Actual.Regularity.stable_paths sol)
  refine ⟨sol.admissible,p.weakData,?_⟩
  intro f hf
  obtain ⟨_,I,hI,h⟩ := sol.equation _ (isTest hT x hf)
  have j := integral_change hT (spatial_marked hT a sol.admissible.2 x u f) hI
  have mf := hf.1.continuous
  have ms := (contDiff_infty_iff_deriv.mp (contDiff_infty_iff_deriv.mp hf.1).2).2.continuous
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,_,j,?_⟩
  filter_upwards [h] with w hw
  intro t
  obtain ⟨_,_,hi,e⟩ := hw (T*t)
  obtain ⟨ii,ei⟩ := drift_change hT k x (X:=X) (w:=w) hf t hi
  refine ⟨mf.integrable_of_hasCompactSupport hf.2,
    ms.integrable_of_hasCompactSupport hf.2.deriv.deriv,ii,?_⟩
  rw [ei,process,pair_change hT k x _ mf,pair_change hT k x _ mf,e]
  dsimp only [k]
  ring

theorem solution (hT : 0 < T) (x : ℝ) (sol : LocalSolution D γ ν X u) :
    let k := powerIndex a.val γ
    LocalSolution (scaledPRM D hT x) γ (focus T k x ν)
      (process T k x X) (field T k x u) :=
  (SHEClosed.Actual.Regularity.stable_iff
    (Rescale.focusNonzero (NNReal.coe_pos.mpr hT) _ _ sol.nonzero)).mpr
    (local_weak hT x sol.weakSolution)

end Unified.Local17.Zoom.Jump

#check Unified.Local17.Zoom.Jump.balance
#print axioms Unified.Local17.Zoom.Jump.balance
#check Unified.Local17.Zoom.Jump.multiplier
#print axioms Unified.Local17.Zoom.Jump.multiplier
#check Unified.Local17.Zoom.Jump.marked
#print axioms Unified.Local17.Zoom.Jump.marked
#check Unified.Local17.Zoom.Jump.spatial_marked
#print axioms Unified.Local17.Zoom.Jump.spatial_marked
#check Unified.Local17.Zoom.Jump.local_weak
#print axioms Unified.Local17.Zoom.Jump.local_weak
#check Unified.Local17.Zoom.Jump.solution
#print axioms Unified.Local17.Zoom.Jump.solution
