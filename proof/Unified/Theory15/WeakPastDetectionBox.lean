import Unified.Theory15.WeakPastDetectionBoxMean

/-! Uniform deterministic dyadic return boxes from the actual solution.
The probability-one event holds for the recovered terminal density and
for every continuous density representing this same terminal measure. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T l a c r : ℝ}

set_option maxHeartbeats 2400000 in
theorem boundary_return_bounds (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (a c : ℝ) :
    ∃ b : ℝ, ∃ hb : b ∈ Ioo (0:ℝ) 1, (∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d) ∧
    ∃ M : ℝ, 0 < M ∧ ∃ A C : ℝ,
      ZoomBounds P (cuts F ht hb.1 hb.2) (recoveredBoundary X T)
        (markedBox X (Local17.Physical.powerIndex α γ) T b M)
        (driftWeight X (Local17.Physical.powerIndex α γ) T b) a c T b A C := by
  obtain ⟨path,left⟩ := weak_past_data sol ht
  have data : Local17.Physical.actualLaw.{v} K α γ ∧ backwardHeat P F X ∧
      ∀ d, Shift.Transition P F X d (K d) := by
    rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
    · exact ⟨Local17.Physical.white_actual_law.{v} h.admissible,gaussianBackwardHeat h,
        (Local17.Zoom.start_of_weak h).state_transition⟩
    exact ⟨Local17.Physical.jump_actual_law.{v} (a:=δ) h.admissible,stableBackwardHeat h,
      (Local17.Zoom.Jump.start_of_local h).state_transition⟩
  obtain ⟨actual,mean,tr⟩ := data
  let k := Local17.Physical.powerIndex α γ
  have scale : zoomKernel K k := Local17.Physical.actual_scaling actual
  obtain ⟨b,hb,dy,M,D,hm,hd,off,aff⟩ := Local17.Physical.boundary_return_step actual
  obtain ⟨A,ha,uniform⟩ := boundary_drift_uniform_mean path mean tr scale ht hb hd aff
  obtain ⟨C,hc,est⟩ := geometry_hit_estimates actual
  have law : hitLaw P F (unitHit K) X k ht (recoveredBoundary X T) :=
    hitFromState path.adapted ht left tr scale
      (fun w => (Shift.recoveredProfile (X T.toNNReal w)).continuous) (weak_fixed_density sol ht)
  have bp := hb.1
  have pos (j : ℕ) : 0 < T*b^j := by positivity
  have le (j : ℕ) : T*b^j ≤ T := mul_le_of_le_one_right ht.le (pow_le_one₀ hb.1.le hb.2.le)
  have dr := driftFromUnit path.adapted path.initial mean tr scale ht hb.1 hb.2 off
  refine ⟨b,hb,dy,M,hm,A,C,ha,hc.le,
    fun x _ j => markedMeas path ht hb.1 hb.2 k M x j,
    fun x _ j => (uniform x j).1,fun _ _ _ => ae_of_all _ fun _ => wideNonneg _ _,
    fun x _ j => (uniform x j).2,fun x _ => dr x,?_⟩
  intro x _ n
  simp only [radius_eq ht hb.1]
  have me : MeasurableSet (ballHit (recoveredBoundary X T) x (Real.sqrt (T*b^n))) :=
    (path.adapted.measurable (i := T.toNNReal)) (detectsMeas x (Real.sqrt (T*b^n)))
  exact ⟨me.nullMeasurableSet,(law.2 _ x (pos n) (le n)).mono
    fun _ hw => hw.trans_le (est.2.1 _)⟩

set_option maxHeartbeats 1400000 in
theorem boundary_box_recurrence_actual (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hl : l < a) (ac : a ≤ c) (hr : c < r) :
    ∃ b ∈ Ioo (0:ℝ) 1, (∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d) ∧
    ∃ M : ℝ, 0 < M ∧ ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc a c ∧ D ⊆ Ioo l r ∧
      ∀ᵐ w ∂P, (recoveredBoundary X T w ∩ Icc a c).Nonempty →
        ∃ᶠ j : ℕ in atTop, ∃ x ∈ D,
          Ioo (x - Real.sqrt (T*b^j)) (x + Real.sqrt (T*b^j)) ⊆ Ioo l r ∧
          w ∈ markedBox X (Local17.Physical.powerIndex α γ) T b M x j := by
  obtain ⟨b,hb,dy,M,hm,A,C,bounds⟩ := boundary_return_bounds sol ht a c
  obtain ⟨D,count,sub,good⟩ := bounds.return_windows ac ht hb.1 hb.2
  refine ⟨b,hb,dy,M,hm,D,count,sub,fun x hx =>
    ⟨hl.trans_le (sub hx).1,(sub hx).2.trans_lt hr⟩,?_⟩
  have small := (radius_zero T hb.1 hb.2).eventually
    (gt_mem_nhds (lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)))
  obtain ⟨N,hN⟩ := eventually_atTop.1 small
  filter_upwards [good] with w hw
  rintro ⟨y,hy⟩
  obtain ⟨n₀,hn⟩ := eventually_atTop.1 (hw 1 zero_lt_one)
  apply frequently_atTop.mpr
  intro m₀
  obtain ⟨x,hx,j,hj,_,mark,_⟩ := hn (n₀ + 2*(N+m₀)) (by omega) y hy
  refine ⟨j,by omega,x,hx,?_,mark⟩
  have hs : radius T b j < min (a-l) (r-c) := hN j (by omega)
  rw [radius_eq ht hb.1] at hs
  obtain ⟨p,q⟩ := lt_min_iff.mp hs
  obtain ⟨xl,xr⟩ := sub hx
  rintro z ⟨zl,zr⟩
  exact ⟨by linarith,by linarith⟩

theorem boundary_box_recurrence_density (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hl : l < a) (ac : a ≤ c) (hr : c < r) :
    ∃ b ∈ Ioo (0:ℝ) 1, (∃ d : ℕ, 1 ≤ d ∧ b = (1/2:ℝ)^d) ∧
    ∃ M : ℝ, 0 < M ∧ ∃ D : Set ℝ, D.Countable ∧ D ⊆ Icc a c ∧ D ⊆ Ioo l r ∧
      ∀ᵐ w ∂P, ∀ f : ℝ → ℝ≥0, Continuous f →
        (X T.toNNReal w : Measure ℝ) = Paths.densityMeasure f →
        (frontier {y | f y = 0} ∩ Icc a c).Nonempty →
        ∃ᶠ j : ℕ in atTop, ∃ x ∈ D,
          Ioo (x - Real.sqrt (T*b^j)) (x + Real.sqrt (T*b^j)) ⊆ Ioo l r ∧
          hitBox M (zoomState (X (T-T*b^j).toNNReal w) (T*b^j)
            (Local17.Physical.powerIndex α γ) x) := by
  obtain ⟨b,hb,dy,M,hm,D,cd,sd,od,returning⟩ := boundary_box_recurrence_actual sol ht hl ac hr
  refine ⟨b,hb,dy,M,hm,D,cd,sd,od,?_⟩
  filter_upwards [returning,weak_fixed_density sol ht] with w hw he
  intro f cf hf hit
  have ef := Paths.density_unique (Shift.recoveredProfile (X T.toNNReal w)).continuous
    cf (he.symm.trans hf)
  have eq : recoveredBoundary X T w = frontier {y | f y = 0} := by
    unfold recoveredBoundary
    rw [ef]
    simp
  rw [← eq] at hit
  exact hw hit

end Unified.Theory15
end

#check @Unified.Theory15.boundary_return_bounds
#print axioms Unified.Theory15.boundary_return_bounds
#check @Unified.Theory15.boundary_box_recurrence_actual
#print axioms Unified.Theory15.boundary_box_recurrence_actual
#check @Unified.Theory15.boundary_box_recurrence_density
#print axioms Unified.Theory15.boundary_box_recurrence_density
