import Unified.DotTakeover.Group13BackClock

/- Scalar identification on every strict prefix. Although the pole
   at the terminal time is singular, the two operator tests here are
   bounded. The resulting scalar process is the genuine stochastic integral. -/
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology TopologicalSpace
open Unified Unified.Stable Unified.Tail Unified.Local17.Backward
open Unified.Local17.ShortRestart Unified.Local16.ClockRoot
open Group13.Absorbing
open SHEClosed.Actual (amplitude amplitude_le)
open SHEClosed.Conditional (Scheme)
open scoped NNReal ENNReal Unified.Conv RealInnerProductSpace
noncomputable section
namespace Group13.Back

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u b : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {a γ x : ℝ} {r : ℝ≥0}

open Unified.Mild
variable {s : ℝ≥0} {J : Mild.Test → Ω → ℝ}

def test (s : ℝ≥0) (x : ℝ) := onTime s (MildKernel.φ 1 x)

omit m in
theorem split_pole (hrs : r ≤ s) (x : ℝ) :
    test r x + tailTest r (test s x) = test s x := by
  funext p
  rcases p with ⟨t,y⟩
  by_cases ht : r < t
  · simp [test,onTime,indicator,ht,ht.not_ge,tailTest]
  have hh := le_of_not_gt ht
  simp [test,onTime,indicator,ht,hh,hh.trans hrs,tailTest]

theorem strict_read (data : Paths.WeakData P F a μ X u)
    (op : Operator P X 1 J) (hrs : r ≤ s) (hs : s < 1) (x : ℝ) :
    Good (tailTest r (test s x)) ∧
      ∀ᵐ w ∂P, start X x s w - start X x r w = J (tailTest r (test s x)) w := by
  have hs' : (s:ℝ) < 1 := by exact_mod_cast hs
  have hr' := (NNReal.coe_le_coe.mpr hrs).trans_lt hs'
  have hs₁ : Good (test s x) := MildKernel.good_onTime hs' x
  have hr₁ : Good (test r x) := MildKernel.good_onTime hr' x
  have ht := tail_good hs₁ r
  refine ⟨ht,?_⟩
  have ha := op.add hr₁ ht
  rw [split_pole hrs x] at ha
  filter_upwards [ha,(op.restrict hs.le).smoothed data.cadlag data.initial hs' x,
    (op.restrict (hrs.trans hs.le)).smoothed data.cadlag data.initial hr' x] with w he hv hu
  change start X x s w = HeatStart.evolve μ 1 x + J (test s x) w at hv
  change start X x r w = HeatStart.evolve μ 1 x + J (test r x) w at hu
  rw [hv,hu,he,Pi.add_apply]
  ring

omit m in
theorem white_test (r : ℝ≥0) (b : Paths.Field Ω) (x : ℝ) :
    (fun t w y => ⟪(1:ℝ), window 0 1 (input r x b) t w y⟫) =
      Gaussian.integrand 1 (after r b) (test 1 x) := by
  funext t w y
  by_cases ht : t ∈ Ioc (0:ℝ≥0) 1
  · simp only [window,ite_eq_left ht,test,onTime,indicator_of_mem ht,
      input,pole,Real.rpow_one,MildKernel.φ,Gaussian.integrand,NNReal.coe_one,
      Real.inner_apply] <;> ring
  simp only [window,ite_eq_right ht,test,onTime,indicator_of_notMem ht,Gaussian.integrand,
    Real.inner_apply,one_mul,mul_zero,zero_mul]

omit m in
theorem jump_test (r : ℝ≥0) (b : Paths.Field Ω) (x : ℝ) :
    markedSlice (fun w t y => ⟪(1:ℝ), input r x b t w y⟫) 0 1 univ =
      timeMarkField 1 (after r b) (test 1 x) := by
  funext z
  rcases z with ⟨w,t,y,v⟩
  by_cases ht : t ∈ Ioc (0:ℝ≥0) 1
  · simp only [markedSlice,indicator_of_mem
      (show (t,y,v) ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 1 from ⟨trivial,ht⟩),
      timeMarkField,test,onTime,indicator_of_mem ht,input,pole,Real.rpow_one,NNReal.coe_one,
      MildKernel.φ,Real.inner_apply] <;> ring
  have h' : (t,y,v) ∉ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc 0 1 := fun hh => ht hh.2
  simp only [markedSlice,indicator_of_notMem h',test,onTime,indicator_of_notMem ht,
    timeMarkField,mul_zero,zero_mul]

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {Z : WhiteNoise P F} {δ : Index} {D : MarkedPRM δ P F}
    {d : Driver P F a} {c : Scheme a}

variable {N : ℝ≥0 → Ω → ℝ} {ι : Type*} [Countable ι] {B : HilbertBasis ι ℝ ℝ}

theorem white_read (data : Paths.WeakData P F 2 μ X u)
    (h : Gaussian.RootInput Z 1 μ X b)
    {hf : ∀ᵐ w ∂P, clock 2 0 1 (input r x b) w ≠ ∞}
    (j : Walsh (H := input r x b) Z B (pole_pred (after_pred h.predictable r) 1 x 1) hf N)
    (hrs : r ≤ s) (hs : s < 1) :
    ∀ᵐ w ∂P, start X x s w - start X x r w = N s w := by
  obtain ⟨J,op,hJ⟩ := h.operator 1
  obtain ⟨hg,hd⟩ := strict_read data op hrs hs x
  have h₁ := hJ _ hg
  rw [← g_mask] at h₁
  obtain ⟨q,k,he⟩ := h₁
  have h₂ := j.scalarize (1:ℝ)
  rw [white_test] at h₂
  obtain ⟨p,l,hy⟩ := h₂
  have e := RegularizedBounds.white_read (φ := MildKernel.φ 1 x) (b := after r b)
    Z hs.le p l q k
  filter_upwards [hd,he,e,hy] with w hd' he' ee hy'
  have hy₀ := hy' s
  simp only [Real.inner_apply,mul_one,one_mul] at hy₀
  exact hd'.trans (he'.trans (ee.trans hy₀.symm))

theorem jump_read (data : Paths.WeakData P F δ.val μ X u)
    (h : Stable.RootInput D 1 μ X b)
    (hf : ∀ᵐ w ∂P, clock δ.val 0 1 (input r x b) w ≠ ∞)
    (j : Jump B D (input r x b) 0 1 univ N)
    (hrs : r ≤ s) (hs : s < 1) :
    ∀ᵐ w ∂P, start X x s w - start X x r w = N s w := by
  obtain ⟨J,op,hJ⟩ := h.operator 1
  obtain ⟨hg,hd⟩ := strict_read data op hrs hs x
  have h₁ := hJ _ hg
  rw [← j_mask] at h₁
  obtain ⟨I,hi,he⟩ := h₁
  have h₂ := j.scalarize (pole_pred (after_pred h.predictable r) 1 x 1) MeasurableSet.univ hf (1:ℝ)
  rw [jump_test] at h₂
  have e := RegularizedBounds.jump_read (φ := MildKernel.φ 1 x) (b := after r b)
    hs.le h₂ hi
  filter_upwards [hd,he,e] with w hd' he' ee
  exact hd'.trans (he'.trans (by simpa only [Real.inner_apply,mul_one,one_mul] using ee))

end Group13.Back
#check Group13.Back.white_read
#check Group13.Back.jump_read
#print axioms Group13.Back.strict_read
#print axioms Group13.Back.white_read
#print axioms Group13.Back.jump_read
