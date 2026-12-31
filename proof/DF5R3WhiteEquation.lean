import DF5R3WhiteLocal

/-! Power balance on the unit slab and the signed mild equation on a single
rescaled white noise. The original two equations can have different starts. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local20.Window.White
set_option maxHeartbeats 1800000

open scoped Unified.Conv
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} {h : ℝ≥0}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {γ B k x : ℝ} {μ ν : FiniteMeasure ℝ}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}

theorem gain_balance (hh : 0 < h) (bal : k*(2-2*γ) = (3-2)/2) :
    gain h * (h:ℝ)^(-k*γ) = (h:ℝ)^(-k) / Real.sqrt h := by
  have hp : 0 < (h:ℝ) := hh
  have he : jac h = (h:ℝ) ^ ((1:ℝ)+1/2) := by
    rw [Real.rpow_add hp,Real.rpow_one,← Real.sqrt_eq_rpow]
    rfl
  rw [gain,he,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le,← Real.rpow_neg hp.le,
    ← Real.rpow_add hp,Real.sqrt_eq_rpow,← Real.rpow_sub hp]
  congr 1
  linarith

omit m in
theorem power_scale (hh : 0 < h) (x : ℝ) (bal : k*(2-2*γ) = (3-2)/2)
    (t : ℝ≥0) (ω : Ω) (y : ℝ) :
    gain h • driver (powerDiff γ (zoom u h k τ x) (zoom v h k τ x))
      (t/h) ω (backSpace h x y) =
      dilation hh k x (Conv.integrand h γ (Shift.density τ u) t ω y -
        Conv.integrand h γ (Shift.density τ v) t ω y) := by
  have hp : 0 < (h:ℝ) := hh
  simp only [driver,emission,powerDiff,NNReal.coe_div,backSpace,zoom_at hh k x,
    Conv.integrand,← sub_smul,map_smul,atom_scale,smul_smul]
  congr 1
  rw [Real.mul_rpow (by positivity) (NNReal.coe_nonneg _),
    Real.mul_rpow (by positivity) (NNReal.coe_nonneg _),← Real.rpow_mul hp.le,
    ← gain_balance hh bal]
  ring

omit m in
theorem tests (hh : 0 < h) (x : ℝ) (bal : k*(2-2*γ) = (3-2)/2) (b : Hilbert) :
    relates h x
      (Tail.Scalar.test 0 h (Conv.integrand h γ (Shift.density τ u)) ((dilation hh k x).adjoint b))
      (Tail.Scalar.test 0 h (Conv.integrand h γ (Shift.density τ v)) ((dilation hh k x).adjoint b))
      (Tail.Scalar.test 0 1 (driver (powerDiff γ (zoom u h k τ x) (zoom v h k τ x))) b) := by
  intro t ω y
  have ht : t/h ∈ Ioc (0:ℝ≥0) 1 ↔ t ∈ Ioc (0:ℝ≥0) h := by
    simpa only [div_self hh.ne'] using scale_range hh t h
  simp only [Tail.Scalar.test,timeWindow,ht]
  split
  · rw [← real_inner_smul_right,power_scale hh x bal,map_sub,inner_sub_right,
      ContinuousLinearMap.adjoint_inner_left,ContinuousLinearMap.adjoint_inner_left]
  · simp

abbrev unitWhite (W : WhiteNoise P F) (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ) :
    WhiteNoise P (unitF hτ hh) := normalized hh x (Shift.randomWhite W hτ)

theorem walsh_scale
    {M N : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}
    (px : Gaussian.Solution W γ μ X u) (py : Gaussian.Solution W γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (bal : k*(2-2*γ) = (3-2)/2)
    (jx : Tail.Walsh (Shift.randomWhite W hτ) Conv.basis (Conv.integrand_pred
      (Shift.field hτ px.paths.predictable) h γ) (((Shift.white_of_solution px).restart hτ).conv_clock h) M)
    (jy : Tail.Walsh (Shift.randomWhite W hτ) Conv.basis (Conv.integrand_pred
      (Shift.field hτ py.paths.predictable) h γ) (((Shift.white_of_solution py).restart hτ).conv_clock h) N)
    {p : Tail.Pred (unitF hτ hh) (readField (powerDiff γ (zoom u h k τ x) (zoom v h k τ x)))}
    {f : ∀ᵐ ω ∂P, Tail.clock 2 0 1
      (driver (powerDiff γ (zoom u h k τ x) (zoom v h k τ x))) ω ≠ ∞}
    (j : Tail.Walsh (unitWhite W hτ hh x) e (driver_pred p) f L) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, dilation hh k x (M t ω - N t ω) = L (t/h) ω := by
  have coord (i : ι) : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      ⟪e i,dilation hh k x (M t ω - N t ω)⟫_ℝ = ⟪e i,L (t/h) ω⟫_ℝ := by
    have ax := jx.scalarize ((dilation hh k x).adjoint (e i))
    have ay := jy.scalarize ((dilation hh k x).adjoint (e i))
    have az := j.scalarize (e i)
    rw [← Tail.Scalar.test_eq] at ax ay az
    obtain ⟨p₁,f₁,h₁⟩ := ax
    obtain ⟨p₂,f₂,h₂⟩ := ay
    obtain ⟨p₃,f₃,h₃⟩ := az
    have w := local_all hh x (Shift.randomWhite W hτ)
      (tests (u:=u) (v:=v) (τ:=τ) hh x bal (e i)) p₁ p₂ p₃ f₁ f₂ f₃
    filter_upwards [h₁,h₂,h₃,w] with ω a b c d t
    rw [← ContinuousLinearMap.adjoint_inner_left,inner_sub_right,a t,b t,c (t/h),← mul_sub,d t]
  filter_upwards [ae_all_iff.mpr coord] with ω he t
  apply e.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,he]

def Equation (W : WhiteNoise P F) (e : HilbertBasis ι ℝ Hilbert)
    (hτ : Stopped F τ) (hh : 0 < h) (γ k x : ℝ)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) :=
  let U := zoom u h k τ x
  let V := zoom v h k τ x
  let σ := signed X Y τ h k x
  ∃ (L : ℝ≥0 → Ω → Hilbert) (p : Tail.Pred (unitF hτ hh) (readField (powerDiff γ U V)))
    (f : ∀ᵐ ω ∂P, Tail.clock 2 0 1 (driver (powerDiff γ U V)) ω ≠ ∞),
    Tail.Walsh (unitWhite W hτ hh x) e (driver_pred p) f L ∧
    Mild P (start (posStart ∘ σ) - start (negStart ∘ σ)) L (U-V)

theorem actual_white_equation (e : HilbertBasis ι ℝ Hilbert)
    (px : Gaussian.Solution W γ μ X u) (py : Gaussian.Solution W γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ) (bal : k*(2-2*γ) = (3-2)/2) :
    Equation W e hτ hh γ k x X Y u v := by
  obtain ⟨M,jx,hx⟩ := Shift.white_mild_at_stop hτ px h
  obtain ⟨N,jy,hy⟩ := Shift.white_mild_at_stop hτ py h
  have hu := zoom_meas px.paths.predictable h k τ x
  have hv := zoom_meas py.paths.predictable h k τ x
  have pu := zoom_pred hτ hh px.paths.predictable k x
  have pv := zoom_pred hτ hh py.paths.predictable k x
  have nu := zoom_nn u hh k τ x
  have nv := zoom_nn v hh k τ x
  have ha : (0:ℝ) < 2 := by norm_num
  have hg := (one_div_pos.mpr ha).trans_le px.admissible.1
  have hb := coeff_bound (P := P) hu hv nu nv hg px.admissible.2 zero_lt_one le_rfl
  have ir := rem_finite (P := P) pu pv hu hv nu nv (by norm_num : (1:ℝ)<2) hg px.admissible.2 zero_lt_one
  have hc := path_clock (U := zoom u h k τ x - zoom v h k τ x)
    (by norm_num : (1:ℝ)<2) le_rfl zero_le_one hb
    (fun ω => (hu ω).sub (hv ω)) (gap_path hh k x hx hy) ir
  rw [forcing_eq] at hc
  obtain ⟨L,j⟩ := Tail.walsh_exists e (unitWhite W hτ hh x)
    (driver_pred (power_pred pu pv γ)) hc
  exact ⟨L,power_pred pu pv γ,hc,j,mild_scale hh hx hy
    (walsh_scale px py hτ hh bal jx jy (p:=power_pred pu pv γ) j)⟩

end Unified.Local20.Window.White

#check @Unified.Local20.Window.White.gain_balance
#print axioms Unified.Local20.Window.White.gain_balance
#check @Unified.Local20.Window.White.power_scale
#print axioms Unified.Local20.Window.White.power_scale
#check @Unified.Local20.Window.White.tests
#print axioms Unified.Local20.Window.White.tests
#check @Unified.Local20.Window.White.walsh_scale
#print axioms Unified.Local20.Window.White.walsh_scale
#check @Unified.Local20.Window.White.Equation
#print axioms Unified.Local20.Window.White.Equation
#check @Unified.Local20.Window.White.actual_white_equation
#print axioms Unified.Local20.Window.White.actual_white_equation
