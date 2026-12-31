import Unified.Local20.WindowMild

/-! The rescaled difference equation is a consequence of the two original
weak equations, for arbitrary finite stopping times. No moment hypothesis
and no new driving process on an extension are required. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
open scoped Unified.Conv
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    {M N : ℝ≥0 → Ω → Conv.Space} {L : ℝ≥0 → Ω → Hilbert}

omit [IsProbabilityMeasure P] in
theorem path_clock {a : ℝ} {b U R : Ω → Field} (ha : 1 < a) (ha' : a ≤ 2) (hB : 0 ≤ B)
    (hb : Coefficient P B b) (hm : ∀ ω, Measurable (U ω))
    (hx : ∀ᵐ ω ∂P, eLpNorm' (weight • U ω) 2 slab ≠ ∞) (hr : FiniteWeighted P a R) :
    ∀ᵐ ω ∂P, Tail.clock a 0 1 (driver (forcing b U R)) ω ≠ ∞ := by
  filter_upwards [hb.meas,hb.bound,ae_of_all P hm,hx,hr.meas,hr.finite]
    with ω hbm hbb hum huf hrm hrf
  have hm : Measurable (forcing b U R ω) := (hbm.mul hum).add hrm
  have hc := clock_mixed_real ha ha' hB (b := b ω) (f := U ω) (R := R ω)
    (hbb.mono fun _ h => (abs_of_nonneg h.1).trans_le h.2) (hbm.mul hum) hrm huf hrf
  have ht := hc.trans_lt ENNReal.ofReal_lt_top
  change eLpNorm' (emission (forcing b U R ω)) a slab < ∞ at ht
  rw [← driver_clock hm a] at ht
  intro he
  have ha₀ := zero_lt_one.trans ha
  rw [he, ENNReal.top_rpow_of_pos (by positivity)] at ht
  exact lt_irrefl _ ht


omit [IsProbabilityMeasure P] in
theorem gap_path (hh : 0 < h) (k x : ℝ)
    (hx : ∀ᵐ ω ∂P, Conv.Represents h (X (τ ω) ω) (Shift.density τ u) M ω)
    (hy : ∀ᵐ ω ∂P, Conv.Represents h (Y (τ ω) ω) (Shift.density τ v) N ω) :
    ∀ᵐ ω ∂P, eLpNorm' (weight • (zoom u h k τ x - zoom v h k τ x) ω) 2 slab ≠ ∞ := by
  let J := fun s ω => dilation hh k x (M (h*s) ω - N (h*s) ω)
  have hs : ∀ᵐ ω ∂P, ∀ t, dilation hh k x (M t ω - N t ω) = J (t/h) ω := by
    filter_upwards with ω t
    simp only [J,mul_div_cancel₀ _ hh.ne']
  filter_upwards [mild_scale hh hx hy hs] with ω hw
  rw [← weighted_two_norm hw]
  exact eNorm_ne_top

theorem actual_equation (e : HilbertBasis ι ℝ Hilbert)
    (px : Stable.LocalSolution D γ μ X u) (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ)
    (bal : k*(a.val-a.val*γ) = (3-a.val)/2) :
    equation D e hτ hh γ k x X Y u v := by
  obtain ⟨M,jx,hx⟩ := Shift.jump_mild_at_stop hτ px h
  obtain ⟨N,jy,hy⟩ := Shift.jump_mild_at_stop hτ py h
  have hu := zoom_meas px.paths.predictable h k τ x
  have hv := zoom_meas py.paths.predictable h k τ x
  have pu := zoom_pred hτ hh px.paths.predictable k x
  have pv := zoom_pred hτ hh py.paths.predictable k x
  have nu := zoom_nn u hh k τ x
  have nv := zoom_nn v hh k τ x
  have ha := zero_lt_one.trans a.property.1
  have hg := (one_div_pos.mpr ha).trans_le px.admissible.1
  have hb := coeff_bound (P := P) hu hv nu nv hg px.admissible.2 zero_lt_one le_rfl
  have ir := rem_finite (P := P) pu pv hu hv nu nv a.property.1 hg px.admissible.2 zero_lt_one
  have hc := path_clock (U := zoom u h k τ x - zoom v h k τ x)
    a.property.1 a.property.2.le zero_le_one hb
    (fun ω => (hu ω).sub (hv ω)) (gap_path hh k x hx hy) ir
  rw [forcing_eq] at hc
  obtain ⟨L,j⟩ := Tail.jump_exists e (unitPRM D hτ hh x)
    (driver_pred (power_pred pu pv γ)) MeasurableSet.univ hc
  exact ⟨L,j,mild_scale hh hx hy (jump_scale px py hτ hh bal jx jy hc j)⟩

end Unified.Local20.Window

#check Unified.Local20.Window.actual_equation
#print axioms Unified.Local20.Window.gap_path
#print axioms Unified.Local20.Window.actual_equation
