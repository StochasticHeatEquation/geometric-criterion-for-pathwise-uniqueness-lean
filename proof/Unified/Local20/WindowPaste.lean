import Unified.Local20.WindowEvent

/-! The driver and equation are identified on each stopping event before
the conditional comparison is taken. -/
open MeasureTheory Set Filter SheTheorem
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ} {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}

omit m in
theorem zoom_local (u : Paths.Field Ω) (h : ℝ≥0) (k x : ℝ) {ω : Ω} {t : ℝ≥0}
    (hw : τ ω = t) : zoom u h k τ x ω = zoom u h k (fun _ => t) x ω := by
  funext p
  simp only [zoom,height,hw]

theorem paste_equation (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hf : (range τ).Finite) (hh : 0 < h)
    (iu : FiniteWeighted P 2 (zoom u h k τ x - zoom v h k τ x))
    (he : ∀ t ∈ range τ, equation D e (τ := fun _ => t)
      (isStoppingTime_const F t) hh γ k x X Y u v) :
    equation D e hτ hh γ k x X Y u v := by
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
  have hc := forcing_clock_finite a.property.1 a.property.2.le zero_le_one hb iu ir
  rw [forcing_eq] at hc
  obtain ⟨M,j⟩ := Tail.jump_exists e (unitPRM D hτ hh x)
    (driver_pred (power_pred pu pv γ)) MeasurableSet.univ hc
  refine ⟨M,j,?_⟩
  unfold Mild
  refine choose_event (Q := fun ω _ => ((start (posStart ∘ signed X Y τ h k x) -
      start (negStart ∘ signed X Y τ h k x)) ω + M 1 ω : Hilbert) =ᵐ[slab]
      weight • (zoom u h k τ x - zoom v h k τ x) ω) hf ?_
  intro t ht
  obtain ⟨N,l,w⟩ := he t ht
  have hj := jump_event (A := {ω | τ ω = t}) j l (fun _ hw => unit_event D hτ hh x hw)
    (by
      intro ω hw
      funext y
      simp only [powerDiff,zoom_local _ _ _ _ (show τ ω = t from hw)])
  filter_upwards [hj,w] with ω hw hw' hω
  have hz : signed X Y τ h k x ω = signed X Y (fun _ => t) h k x ω := by
    simp only [signed,startAt,sample,hω]
  simp only [Pi.sub_apply,start,Function.comp_apply,hz,hw hω 1,zoom_local _ _ _ _ hω]
  exact hw'

theorem finite_witness (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hf : (range τ).Finite) (hh : 0 < h) (hG : G ≤ hτ.measurableSpace)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a))
    (ix : ∀ t ∈ range τ, Integrable (fun ω => (X t ω : Measure ℝ).real univ) P)
    (iy : ∀ t ∈ range τ, Integrable (fun ω => (Y t ω : Measure ℝ).real univ) P)
    (iu : ∀ t ∈ range τ, FiniteWeighted P 2
      (zoom u h k (fun _ => t) x - zoom v h k (fun _ => t) x))
    (he : ∀ t ∈ range τ, equation D e (τ := fun _ => t)
      (isStoppingTime_const F t) hh γ k x X Y u v) :
    result G hτ.measurableSpace P X Y u v a γ B k x h τ := by
  have hw := paste_weighted (U := fun r => zoom u h k r x - zoom v h k r x)
    hτ hf (fun ω t ht => by simp only [Pi.sub_apply,zoom_local _ _ _ _ ht]) iu
  exact stopped_witness px py hτ hh hG hB hsmall (finite_mass hτ hf ix)
    (finite_mass hτ hf iy) hw (paste_equation px py hτ hf hh hw he)

theorem deterministic_witness (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v) (s : ℝ≥0) (hh : 0 < h)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a))
    (ix : Integrable (fun ω => (X s ω : Measure ℝ).real univ) P)
    (iy : Integrable (fun ω => (Y s ω : Measure ℝ).real univ) P)
    (iu : FiniteWeighted P 2 (zoom u h k (fun _ => s) x - zoom v h k (fun _ => s) x))
    (he : equation D e (τ := fun _ => s) (isStoppingTime_const F s) hh γ k x X Y u v) :
    result (F ((s:ℝ)-400*(h:ℝ)).toNNReal) (F s) P X Y u v a γ B k x h (fun _ => s) := by
  have hs : ((s:ℝ)-400*(h:ℝ)).toNNReal ≤ s :=
    Real.toNNReal_le_iff_le_coe.mpr (sub_le_self _ (by positivity))
  have hG : F ((s:ℝ)-400*(h:ℝ)).toNNReal ≤ (isStoppingTime_const F s).measurableSpace := by
    rw [IsStoppingTime.measurableSpace_const]
    exact F.mono hs
  have hr := stopped_witness px py (τ := fun _ => s) (isStoppingTime_const F s)
    hh hG hB hsmall ix iy iu he
  rw [IsStoppingTime.measurableSpace_const] at hr
  exact hr

end Unified.Local20.Window

#check Unified.Local20.Window.finite_witness
#check Unified.Local20.Window.deterministic_witness
#print axioms Unified.Local20.Window.paste_equation
#print axioms Unified.Local20.Window.finite_witness
#print axioms Unified.Local20.Window.deterministic_witness
