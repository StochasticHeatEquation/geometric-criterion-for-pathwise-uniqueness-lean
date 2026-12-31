import Unified.Group16Stop.LinearStopRestriction
import Unified.Local20.SingleBefore
import Unified.ConvStable

/-! The actual scalar compensated integral is taken on the SAME fixed
mark/space region for all three integrands. No alpha clock appears in
the stopping argument. The last theorem constructs the third Jump
directly from the repository's jump_exists when b has bounded support. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.Group16Stop
open Unified.Conv Unified.Couple.Lip Unified.Theory10
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {T : ℝ≥0} {D : Set ℝ}
    {b c u v : ScalarField Ω} {L C : ℝ} {σ : Ω → ℝ≥0}
    {μ : Start Ω} {R R' : Source Ω}

open Unified.Stable
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {N : MarkedPRM a P F} {S : Set Point}
    {X Y Z : ℝ≥0 → Ω → Space}

-- The deterministic linear functional law, as in Local20.Single.Scalar,
-- on the unweighted full output space with general horizon and region.
def MarkedRead (N : MarkedPRM a P F) (S : Set Point) (T : ℝ≥0)
    (G : Input Ω) (X : ℝ≥0 → Ω → Space) : Prop :=
  ∀ x : Space, Compensated N (markedSlice (fun ω s y => ⟪x,G s ω y⟫) 0 T S)
    (fun t ω => ⟪x,X t ω⟫)

omit m [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
private theorem cut_marked_read (A : Heat) (T : ℝ≥0) (b u v : ScalarField Ω)
    (σ : Ω → ℝ≥0) (S : Set Point) (x : Space) (z : Ω × Point) :
    markedSlice (fun ω s y => ⟪x,drive A T b (diffAt σ u v) s ω y⟫) 0 T S z =
    if (z.2.1 : WithTop ℝ≥0) ≤ liftTime σ z.1 then
      (markedSlice (fun ω s y => ⟪x,drive A T b u s ω y⟫) 0 T S -
       markedSlice (fun ω s y => ⟪x,drive A T b v s ω y⟫) 0 T S) z else 0 := by
  simp only [markedSlice, Pi.sub_apply]
  by_cases hm : z.2 ∈ S ∩ Prod.fst ⁻¹' Ioc (0 : ℝ≥0) T
  · rw [indicator_of_mem hm, indicator_of_mem hm, indicator_of_mem hm,
      drive_coord_stop]
    by_cases h : (z.2.1 : WithTop ℝ≥0) ≤ liftTime σ z.1
    · rw [ite_eq_left h, ite_eq_left h, sub_mul]
    · rw [ite_eq_right h, ite_eq_right h, zero_mul]
  · rw [indicator_of_notMem hm, indicator_of_notMem hm, indicator_of_notMem hm,
      sub_self, ite_self]

theorem linear_stop_marked (A : Heat)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (X T))
    (hv : Mild P F T D A μ R' c v (Y T))
    (hx : MarkedRead N S T (drive A T b u) X)
    (hy : MarkedRead N S T (drive A T b v) Y)
    (hz : MarkedRead N S T (drive A T b (diffAt σ u v)) Z) :
    Restricted P F T D σ A c u v (Z T) := by
  refine assemble A hc hs hR hu hv (rational_strip hT ?_)
  intro r _ x
  have hi := (hx (past r x)).sub (hy (past r x))
  have hj := hz (past r x)
  have step := Unified.Local20.Single.compensated_before (t := r) (T := T) hs hi hj
  refine (step ?_ ?_).mono fun ω e hr => e (WithTop.coe_le_coe.mpr hr)
  · exact cut_marked_read A T b u v σ S (past r x)
  · intro z h
    have h₁ := past_drive A x b u T r z.2.1 z.1 z.2.2.1 h
    have h₂ := past_drive A x b v T r z.2.1 z.1 z.2.2.1 h
    simp [markedSlice, indicator, h₁, h₂]

-- Construct the third integral directly from the two given processes.
-- This needs neither a finite-volume domain nor an alpha-clock assumption.
def stoppedProcess (σ : Ω → ℝ≥0) (X Y : ℝ≥0 → Ω → Space) (t : ℝ≥0) (ω : Ω) :=
  X (min (σ ω) t) ω - Y (min (σ ω) t) ω

private theorem compensated_cut {g f : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (hs : IsStoppingTime F (liftTime σ)) (hi : Compensated N g I)
    (he : ∀ z, f z = if (z.2.1 : WithTop ℝ≥0) ≤ liftTime σ z.1 then g z else 0) :
    Compensated N f (fun t ω => I (min (σ ω) t) ω) := by
  have h := hi.sub (hi.after_stop (τ := σ) hs)
  change Compensated N (g - (later σ).indicator g)
    (I - (fun t ω => I t ω - I (min (σ ω) t) ω)) at h
  have hcut : g - (later σ).indicator g = f := by
    funext z
    simp only [Pi.sub_apply, he, liftTime, WithTop.coe_le_coe]
    by_cases hz : z.2.1 ≤ σ z.1
    · have hm : z ∉ later σ := not_lt.mpr hz
      rw [indicator_of_notMem hm, sub_zero, ite_eq_left hz]
    · have hm : z ∈ later σ := lt_of_not_ge hz
      rw [indicator_of_mem hm, sub_self, ite_eq_right hz]
  have hproc : I - (fun t ω => I t ω - I (min (σ ω) t) ω) =
      (fun t ω => I (min (σ ω) t) ω) := by
    funext t ω
    simp only [Pi.sub_apply, sub_sub_cancel]
  rw [hcut, hproc] at h
  exact h

theorem linear_stop_marked_construct (A : Heat)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (X T))
    (hv : Mild P F T D A μ R' c v (Y T))
    (hx : MarkedRead N S T (drive A T b u) X)
    (hy : MarkedRead N S T (drive A T b v) Y) :
    MarkedRead N S T (drive A T b (diffAt σ u v)) (stoppedProcess σ X Y) ∧
    Restricted P F T D σ A c u v (stoppedProcess σ X Y T) := by
  have hz : MarkedRead N S T (drive A T b (diffAt σ u v)) (stoppedProcess σ X Y) := by
    intro x
    simp only [stoppedProcess, inner_sub_right]
    exact compensated_cut hs ((hx x).sub (hy x)) (cut_marked_read A T b u v σ S x)
  exact ⟨hz, linear_stop_marked A hb hc hs hT hR hu hv hx hy hz⟩

-- Convert the space-time input to Theory10.Square on an arbitrary
-- spatial subset. This is a pathwise change of time coordinates.
omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem InputL2.square {G : Input Ω} (h : InputL2 P F T G) (U : Set ℝ) :
    Square P T U G := by
  filter_upwards [h.mem] with ω hm
  have hx : Measurable (vecTest G ω) := (vec_meas h.pred).comp measurable_prodMk_left
  have he : power T univ G ω = ∫⁻ p, ‖slice G ω p‖ₑ ^ 2 ∂Clock.spaceTime T := by
    rw [power, box, timeSpace, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ (hx.eNorm.pow_const (2 : ℕ)).aemeasurable,
      Clock.spaceTime, lintegral_prod _ ((slice_meas h.pred ω).eNorm.pow_const (2 : ℕ)).aemeasurable,
      Unified.Clock.time_comap]
    simp only [slice, Real.toNNReal_coe, vecTest]
  have hf : power T univ G ω ≠ ∞ := by
    rw [he, ← lp_sq hm.aestronglyMeasurable]
    exact ENNReal.pow_ne_top hm.eLpNorm_lt_top.ne
  have hh : MemLp (vecTest G ω) 2 (box T univ) := by
    rw [memLp_iff_lintegral_rpow_eNorm_lt_top two_ne_zero ENNReal.ofNat_ne_top
      hx.aestronglyMeasurable]
    simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_ofNat, power] using lt_top_iff_ne_top.mpr hf
  exact hh.mono_measure (Measure.restrict_mono_set _
    (show Ioc 0 T ×ˢ U ⊆ Ioc 0 T ×ˢ (univ : Set ℝ) from fun _ e => ⟨e.1, trivial⟩))

theorem linear_stop_jump (A : Heat) (hS : MeasurableSet S)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    {U : Set ℝ} (hm : MeasurableSet U) (hU : Bornology.IsBounded U)
    (hsupp : ∀ s ω y, y ∉ U → b s ω y = 0)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (X T))
    (hv : Mild P F T D A μ R' c v (Y T))
    (hx : Tail.Jump Conv.basis N (drive A T b u) 0 T S X)
    (hy : Tail.Jump Conv.basis N (drive A T b v) 0 T S Y) :
    ∃ Z, Tail.Jump Conv.basis N (drive A T b (diffAt σ u v)) 0 T S Z ∧
      Restricted P F T D σ A c u v (Z T) := by
  have hb' : Multiplier F U b L := ⟨hb.pred, hb.nonneg, hb.bound, hsupp⟩
  have clk (w : ScalarField Ω) (hw : FieldL2 P F T w) :
      ∀ᵐ ω ∂P, Tail.clock a.val 0 T (drive A T b w) ω ≠ ∞ :=
    jump_clock hm hU a (drive_supp A hb' T w) ((hw.drive_input A hb').square U)
  have hd := hu.1.stopped hv.1 hs
  have hg := hu.1.drive_input A hb
  have hk := hv.1.drive_input A hb
  have hw := hd.drive_input A hb
  obtain ⟨Z,hz⟩ := Tail.jump_exists Conv.basis N hw.pred hS (clk _ hd)
  refine ⟨Z, hz, linear_stop_marked (N := N) (S := S)
    (X := X) (Y := Y) (Z := Z) A hb hc hs hT hR hu hv ?_ ?_ ?_⟩
  · exact fun x => hx.scalarize hg.pred hS (clk _ hu.1) x
  · exact fun x => hy.scalarize hk.pred hS (clk _ hv.1) x
  · exact fun x => hz.scalarize hw.pred hS (clk _ hd) x

end Unified.Group16Stop

#check Unified.Group16Stop.linear_stop_marked
#print axioms Unified.Group16Stop.linear_stop_marked
#check Unified.Group16Stop.linear_stop_marked_construct
#print axioms Unified.Group16Stop.linear_stop_marked_construct
#check Unified.Group16Stop.linear_stop_jump
#print axioms Unified.Group16Stop.linear_stop_jump
