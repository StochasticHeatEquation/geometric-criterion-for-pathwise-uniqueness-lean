import Unified.Theory15.WeakPastDetectionLaw

/-! A conditional corollary for the law of B. Use the one-window lower
bound at the actual nonzero state and the backward heat mean. Positivity
of a probability for each open set does not assert simultaneous pathwise
positivity of the random measure on all open sets. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace Unified.Theory15
universe v
local notation "FM" => FiniteMeasure ℝ

theorem positive_hit_nonzero_state {K : ℝ≥0 → Kernel FM FM} {α γ : ℝ}
    (actual : Local17.Physical.actualLaw.{v} K α γ) {ν : FM} (hn : ν ≠ 0) :
    0 < unitHit K ν := by
  have z : 0 < heatMoment ν 1 := Local17.Physical.moment_pos ⟨ν,hn⟩ zero_lt_one
  let L := max (heatMoment ν 1)⁻¹ (heatMoment ν 128)
  have lp : 0 < L := (inv_pos.mpr z).trans_le (le_max_left _ _)
  have box : hitBox L ν := by
    refine ⟨?_,le_max_right _ _⟩
    have h := inv_anti₀ (inv_pos.mpr z) (show (heatMoment ν 1)⁻¹ ≤ L from le_max_left _ _)
    rwa [inv_inv] at h
  obtain ⟨_,_,est⟩ := geometry_hit_estimates actual
  obtain ⟨_,p,low⟩ := est.2.2 L lp
  exact p.trans_le (low ν box)

theorem open_contains_terminal_window {T : ℝ} (ht : 0 < T) {U : Set ℝ}
    (hu : IsOpen U) (ne : U.Nonempty) :
    ∃ s x : ℝ, 0 < s ∧ s ≤ T ∧ Ioo (x-Real.sqrt s) (x+Real.sqrt s) ⊆ U := by
  obtain ⟨x,hx⟩ := ne
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp hu x hx
  let s := min T (r^2)
  have pos : 0 < s := lt_min ht (by positivity)
  have rs : Real.sqrt s ≤ r :=
    (Real.sqrt_le_sqrt (show s ≤ r^2 from min_le_right _ _)).trans_eq (Real.sqrt_sq hr.le)
  refine ⟨s,x,pos,min_le_left _ _,?_⟩
  intro y hy
  apply sub
  rw [Metric.mem_ball,Real.dist_eq,abs_lt]
  constructor <;> linarith [hy.1,hy.2]

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {K : ℝ≥0 → Kernel FM FM} {α γ T : ℝ} {B : Ω → Measure ℝ}

/-- If the start is nonzero, no deterministic time has a.s. zero state.
This is weaker than pathwise survival. -/
theorem weak_state_not_ae_zero (sol : BoundaryPower P F μ X u K α γ)
    (ne : μ ≠ 0) (t : ℝ) (ht : 0 ≤ t) :
    ¬ (∀ᵐ w ∂P, X t.toNNReal w = 0) := by
  intro hz
  obtain ⟨_,path,_,mean,_⟩ := weak_dyadic_data sol (show (0:ℝ) < 1 from zero_lt_one)
  rcases ht.eq_or_lt with eq|pos
  · rw [← eq,Real.toNNReal_zero] at hz
    obtain ⟨w,i,e⟩ := (path.initial.and hz).exists
    exact ne (i.symm.trans e)
  have ce := (mean 0 t 1 0 le_rfl pos zero_lt_one).2
  simp only [zero_add,Real.toNNReal_zero,Local17.Physical.centered] at ce
  have z : (fun w => Local17.Physical.moment (X t.toNNReal w) 1) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [hz] with w hw
    simp [hw]
  have c := condExp_congr_ae (m := F 0) z
  rw [condExp_zero] at c
  obtain ⟨w,e,i⟩ := ((ce.symm.trans c).and path.initial).exists
  change Local17.Physical.moment (X 0 w) (t+1) = 0 at e
  rw [i] at e
  exact (Local17.Physical.moment_pos ⟨μ,ne⟩ (show 0 < t+1 by positivity)).ne' e

theorem weak_boundary_empty_zero_start (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (zero : μ = 0) :
    ∀ᵐ w ∂P, recoveredBoundary X T w = ∅ := by
  obtain ⟨actual,path,_⟩ := weak_dyadic_data sol ht
  have laws : ∀ t, P.map (X t) = K t μ := by
    rcases sol with ⟨W,h,rfl,rfl⟩ | ⟨δ,N,h,rfl,rfl⟩
    · exact Shift.white_from_state (Local17.Zoom.start_of_weak h)
    · exact Shift.jump_from_state (Local17.Zoom.Jump.start_of_local h)
  have law0 := laws T.toNNReal
  rw [zero, (Local17.Physical.actual_states actual).2.2] at law0
  have hz : ∀ᵐ w ∂P, X T.toNNReal w = 0 := by
    apply ae_of_ae_map (p := fun ν => ν = 0)
      (path.adapted.measurable (i := T.toNNReal)).aemeasurable
    rw [law0, ae_dirac_eq' measurable_null_state]
    exact eventually_pure.mpr rfl
  filter_upwards [weak_fixed_density sol ht,hz] with w hw he
  have e : (Shift.recoveredProfile (X T.toNNReal w) : ℝ → ℝ≥0) = fun _ => 0 :=
    Paths.density_unique (Shift.recoveredProfile _).continuous continuous_const
      (by rw [← hw,he]; simp [Paths.densityMeasure])
  unfold recoveredBoundary
  simp [e]

theorem boundary_window_positive (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (ne : μ ≠ 0) (pre : Measurable[beforeTerminal F T] B)
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w)
    (s x : ℝ) (hs : 0 < s) (le : s ≤ T) :
    0 < P {w | 0 < B w (Ioo (x-Real.sqrt s) (x+Real.sqrt s))} := by
  let E := {w | 0 < B w (Ioo (x-Real.sqrt s) (x+Real.sqrt s))}
  by_contra notpos
  have null : P E = 0 := le_antisymm (not_lt.mp notpos) bot_le
  have outside : ∀ᵐ w ∂P, w ∉ E := by
    rw [ae_iff]
    simpa using null
  have z : E.indicator (fun _ => (1:ℝ)) =ᵐ[P] (0 : Ω → ℝ) := by
    filter_upwards [outside] with w hw
    exact indicator_of_notMem hw _
  have cz := condExp_congr_ae (m := F (T-s).toNNReal) z
  rw [condExp_zero] at cz
  have law := supplied_interval_mass_conditional sol ht pre supp s x hs le
  apply weak_state_not_ae_zero sol ne (T-s) (sub_nonneg.mpr le)
  filter_upwards [law.symm.trans cz] with w hw
  by_contra bad
  have nonzero := focusNonzero hs (SHEClosed.Joint.scaling α γ) x bad
  exact (positive_hit_nonzero_state (weak_dyadic_data sol ht).1 nonzero).ne' hw

theorem supplied_open_mass_probability_pos_iff (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (pre : Measurable[beforeTerminal F T] B)
    (supp : ∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w)
    (U : Set ℝ) (hu : IsOpen U) :
    0 < (P.map B) {ν | 0 < ν U} ↔ μ ≠ 0 ∧ U.Nonempty := by
  have mb : Measurable B := pre.mono (beforeTerminal_le F T) le_rfl
  rw [Measure.map_apply mb (measurable_positive_mass hu)]
  change 0 < P {w | 0 < B w U} ↔ _
  constructor
  · intro pos
    constructor
    · intro hz
      have emp := weak_boundary_empty_zero_start sol ht hz
      have bad : ∀ᵐ w ∂P, ¬ 0 < B w U := by
        filter_upwards [emp,boundary_all_open_tests supp] with w he h
        rw [h.2.2.2 U hu,he]
        simp
      have hzero : P {w | 0 < B w U} = 0 := by
        rw [ae_iff] at bad
        simpa only [not_not] using bad
      exact pos.ne' hzero
    · by_contra emp
      rw [Set.not_nonempty_iff_eq_empty.mp emp] at pos
      simp at pos
  · rintro ⟨ne,nn⟩
    obtain ⟨s,x,hs,le,sub⟩ := open_contains_terminal_window ht hu nn
    refine (boundary_window_positive sol ht ne pre supp s x hs le).trans_le
      (measure_mono ?_)
    exact fun w hw => lt_of_lt_of_le hw (measure_mono sub)

open SHEClosed.Joint
variable {Φ : FM → ℝ} {ρ D θ β L : ℝ}

set_option maxHeartbeats 1400000 in
/-- For the supplied dyadic limit, every nonempty open target has positive
probability of positive B mass exactly when the finite start is nonzero. -/
theorem dyadic_open_mass_nontrivial
    (sol : BoundaryPower P F μ X u K α γ)
    (ht : 0 < T) (hp : 0 < ρ) (hr : ρ < 1/2)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (low : positiveBoxes Φ) (hθ : 0 < θ) (reg : spectralHolder Φ D θ)
    (wider : ∀ d : ℝ, 128 ≤ d → ∀ p : ℝ, 1/8 ≤ p → p ≤ 3/4 →
      ∃ c : ℝ, unitWeight K (scaling α γ) ρ d p c)
    (eigen : ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ ν,
      unitQ K (scaling α γ) b Φ ν = b ^ ρ * Φ ν)
    (hl : 0 < L) (hb : 0 < β) (sb : β < 1)
    (dy : ∃ d : ℕ, 1 ≤ d ∧ β = (1/2:ℝ)^d)
    (drift : ∀ ν, ¬ hitBox L ν → unitQ K (scaling α γ) β (wide 128) ν ≤
      (β * Real.sqrt β) * wide 128 ν)
    (lim : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      realVague (fun n : ℕ => volume.withDensity
        (boundaryDensity Φ X (scaling α γ) ρ T (T * (1/2:ℝ)^n) w)) (B w)) :
    Measurable[beforeTerminal F T] B ∧ IsProbabilityMeasure (P.map B) ∧
    (∀ᵐ w ∂P, (B w).support = recoveredBoundary X T w) ∧
    (μ = 0 → ∀ᵐ w ∂P, B w = 0) ∧
    ∀ U : Set ℝ, IsOpen U →
      (0 < (P.map B) {ν | 0 < ν U} ↔ μ ≠ 0 ∧ U.Nonempty) := by
  obtain ⟨pre,_,pr,both,_⟩ := boundary_support_probability sol ht hp hr mf dom low
    hθ reg wider eigen hl hb sb dy drift lim
  have supp := both.mono fun _ h => h.2.1
  refine ⟨pre,pr,supp,?_,supplied_open_mass_probability_pos_iff sol ht pre supp⟩
  intro zero
  filter_upwards [weak_boundary_empty_zero_start sol ht zero,supp] with w he hs
  exact Measure.support_eq_empty_iff.mp (hs.trans he)

end Unified.Theory15
end

#check @Unified.Theory15.positive_hit_nonzero_state
#print axioms Unified.Theory15.positive_hit_nonzero_state
#check @Unified.Theory15.open_contains_terminal_window
#print axioms Unified.Theory15.open_contains_terminal_window
#check @Unified.Theory15.weak_state_not_ae_zero
#print axioms Unified.Theory15.weak_state_not_ae_zero
#check @Unified.Theory15.weak_boundary_empty_zero_start
#print axioms Unified.Theory15.weak_boundary_empty_zero_start
#check @Unified.Theory15.boundary_window_positive
#print axioms Unified.Theory15.boundary_window_positive
#check @Unified.Theory15.supplied_open_mass_probability_pos_iff
#print axioms Unified.Theory15.supplied_open_mass_probability_pos_iff
#check @Unified.Theory15.dyadic_open_mass_nontrivial
#print axioms Unified.Theory15.dyadic_open_mass_nontrivial
