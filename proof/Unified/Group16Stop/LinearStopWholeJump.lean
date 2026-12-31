import Unified.Group16Stop.FiniteMarkRead
import Unified.Group16Stop.LinearStopBand
import Unified.TailJumpLocal

/-!
Transfer whole-line basis reads to the stopped Hilbert integral.
The two input bases and the output basis need not coincide.
-/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.Group16Stop
open Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Stable
open Unified.Local20.Single (variance)
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {T : ℝ≥0} {a : Stable.Index} {N : MarkedPRM a P F} {S : Set Point} {V : Set ℝ}
    {G : Input Ω} {X Y Z : ℝ≥0 → Ω → Space}

/-- An actual compensated read is measurable at time t. The scalar
representative need not itself have been selected by the construction. -/
private theorem read_measurable {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    (h : Compensated N g I) (t : ℝ≥0) : Measurable[F t] (I t) := by
  obtain ⟨J,hj,ha,_,_⟩ := (N.exists_compensated_iff h.predictable).mpr h.localCost
  intro B hB
  refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (ha t hB) ?_
  filter_upwards [h.unique hj] with ω he
  change (I t ω ∈ B) ↔ (J t ω ∈ B)
  rw [he t]

private theorem adapted_reads (h : MarkedRead N S T G X) : Adapted F X := by
  classical
  intro t
  let : MeasurableSpace Ω := F t
  obtain ⟨w,hw⟩ := exists_seq_tendsto (atTop : Filter (Finset Conv.indices))
  apply measurable_of_tendsto_metrizable (f := fun n ω =>
    ∑ i ∈ w n, (Conv.basis.repr (X t ω)) i • Conv.basis i)
  · intro n
    apply Finset.measurable_fun_sum
    intro i _
    simp only [HilbertBasis.repr_apply_apply]
    exact (read_measurable (m := m) (h (Conv.basis i)) t).smul measurable_const
  exact tendsto_pi_nhds.mpr fun ω => (Conv.basis.hasSum_repr (X t ω)).comp hw

variable {ι κ δ : Type*} [Countable ι] [Countable κ]
    {d : HilbertBasis ι ℝ Space} {e : HilbertBasis κ ℝ Space}

/-- No boundedness condition on supp G or on the test direction. -/
theorem markedRead_of_jump_square (j : Tail.Jump d N G 0 T S X)
    (h : InputL2 P F T G) (hS : MeasurableSet S) (hv : MeasurableSet V)
    (hv2 : variance a V ≠ ∞) (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) :
    MarkedRead N S T G X :=
  fun x => jump_scalarize_square j h.pred (h.square univ) hS hv hv2 hSV x

/-- Any two versions based on different orthonormal bases are
indistinguishable as Hilbert-valued processes. -/
theorem jump_versions_square (hx : Tail.Jump d N G 0 T S X)
    (hy : Tail.Jump e N G 0 T S Y) (h : InputL2 P F T G)
    (hS : MeasurableSet S) (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V) :
    ∀ᵐ ω ∂P, ∀ t, X t ω = Y t ω := by
  have hr := markedRead_of_jump_square hx h hS hv hv2 hSV
  have hx' : Tail.Jump e N G 0 T S X := ⟨hx.1, hx.2.1, fun i => hr (e i)⟩
  exact hx'.unique hy

variable {b c u v : ScalarField Ω} {L C : ℝ} {D : Set ℝ}
    {σ : Ω → ℝ≥0} {μ : Start Ω} {R R' : Source Ω}

/-- Construct a Jump in any output basis from only the two original
basis integrals. Return both the all-direction reads and the strip L2
equation for this concrete stopped process. -/
theorem linear_stop_jump_square (f : HilbertBasis δ ℝ Space) (A : Heat)
    (hS : MeasurableSet S) (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (X T))
    (hu' : Mild P F T D A μ R' c v (Y T))
    (hx : Tail.Jump d N (drive A T b u) 0 T S X)
    (hy : Tail.Jump e N (drive A T b v) 0 T S Y) :
    Tail.Jump f N (drive A T b (diffAt σ u v)) 0 T S (stoppedProcess σ X Y) ∧
    MarkedRead N S T (drive A T b (diffAt σ u v)) (stoppedProcess σ X Y) ∧
    Restricted P F T D σ A c u v (stoppedProcess σ X Y T) := by
  have rx := markedRead_of_jump_square hx (hu.1.drive_input A hb) hS hv hv2 hSV
  have ry := markedRead_of_jump_square hy (hu'.1.drive_input A hb) hS hv hv2 hSV
  obtain ⟨rz,hr⟩ := linear_stop_marked_construct A hb hc hs hT hR hu hu' rx ry
  refine ⟨⟨adapted_reads rz, ?_, fun i => rz (f i)⟩, rz, hr⟩
  intro ω
  exact (Tail.cadlag_min (hx.2.1 ω) (σ ω)).sub (Tail.cadlag_min (hy.2.1 ω) (σ ω))

/-- If the stopped driver is already integrated, identify the result at
all times, then transport the L2 equality to that exact representative. -/
theorem linear_stop_jump_version [Countable δ] {f : HilbertBasis δ ℝ Space} (A : Heat)
    (hS : MeasurableSet S) (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hSV : ∀ p ∈ S, 0 < p.2.2 → p.2.2 ∈ V)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (X T))
    (hu' : Mild P F T D A μ R' c v (Y T))
    (hx : Tail.Jump d N (drive A T b u) 0 T S X)
    (hy : Tail.Jump e N (drive A T b v) 0 T S Y)
    (hz : Tail.Jump f N (drive A T b (diffAt σ u v)) 0 T S Z) :
    (∀ᵐ ω ∂P, ∀ t, Z t ω = X (min (σ ω) t) ω - Y (min (σ ω) t) ω) ∧
    Restricted P F T D σ A c u v (Z T) := by
  obtain ⟨hz',_,hr⟩ := linear_stop_jump_square f A hS hv hv2 hSV hb hc hs hT hR hu hu' hx hy
  have he := hz.unique hz'
  refine ⟨he, hr.1, ?_⟩
  filter_upwards [he, hr.2] with ω hω hw
  have hm : masked σ A c (diffAt σ u v) (Z T) ω =
      masked σ A c (diffAt σ u v) (stoppedProcess σ X Y T) ω := by
    funext p
    simp only [masked, value, hω T]
  rw [hm]
  exact hw

/-- Paper instance: arbitrary measurable space mask U (including univ)
and finite-variance mark band V. No support restriction on b other
than zero extension from the physical domain D. -/
theorem linear_stop_finite_band (A : Heat) {U : Set ℝ}
    (hU : MeasurableSet U) (hv : MeasurableSet V) (hv2 : variance a V ≠ ∞)
    (hb : Multiplier F D b L) (hc : Multiplier F D c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P D σ R R')
    (hu : Mild P F T D A μ R c u (X T))
    (hu' : Mild P F T D A μ R' c v (Y T))
    (hx : Tail.Jump d N (drive A T b u) 0 T (bandSet U V) X)
    (hy : Tail.Jump e N (drive A T b v) 0 T (bandSet U V) Y) :
    ∃ Z, Tail.Jump Conv.basis N (drive A T b (diffAt σ u v)) 0 T (bandSet U V) Z ∧
      Restricted P F T D σ A c u v (Z T) := by
  have hS : MeasurableSet (bandSet U V) := measurable_snd (hU.prod hv)
  have hSV : ∀ p ∈ bandSet U V, 0 < p.2.2 → p.2.2 ∈ V := fun _ hp _ => hp.2
  obtain ⟨hz,_,hr⟩ :=
    linear_stop_jump_square Conv.basis A hS hv hv2 hSV hb hc hs hT hR hu hu' hx hy
  exact ⟨stoppedProcess σ X Y, hz, hr⟩

/-- Whole space, free heat and the actual interval (0,M] of marks.
The second moment is obtained from the existing stable mark measure. -/
theorem linear_stop_line_small_jumps {M : ℝ} (hM : 0 < M)
    (hb : Multiplier F univ b L) (hc : Multiplier F univ c C)
    (hs : IsStoppingTime F (liftTime σ)) (hT : ∀ᵐ ω ∂P, σ ω ≤ T)
    (hR : SameSource P univ σ R R')
    (hu : Mild P F T univ freeHeat μ R c u (X T))
    (hu' : Mild P F T univ freeHeat μ R' c v (Y T))
    (hx : Tail.Jump d N (drive freeHeat T b u) 0 T (bandSet univ (Ioc 0 M)) X)
    (hy : Tail.Jump e N (drive freeHeat T b v) 0 T (bandSet univ (Ioc 0 M)) Y) :
    ∃ Z, Tail.Jump Conv.basis N (drive freeHeat T b (diffAt σ u v)) 0 T
      (bandSet univ (Ioc 0 M)) Z ∧ Restricted P F T univ σ freeHeat c u v (Z T) :=
  linear_stop_finite_band freeHeat MeasurableSet.univ measurableSet_Ioc
    (Local20.Single.variance_fin a hM) hb hc hs hT hR hu hu' hx hy

end Unified.Group16Stop

#check Unified.Group16Stop.markedRead_of_jump_square
#print axioms Unified.Group16Stop.markedRead_of_jump_square
#check Unified.Group16Stop.jump_versions_square
#print axioms Unified.Group16Stop.jump_versions_square
#check Unified.Group16Stop.linear_stop_jump_square
#print axioms Unified.Group16Stop.linear_stop_jump_square
#check Unified.Group16Stop.linear_stop_jump_version
#print axioms Unified.Group16Stop.linear_stop_jump_version
#check Unified.Group16Stop.linear_stop_finite_band
#print axioms Unified.Group16Stop.linear_stop_finite_band
#check Unified.Group16Stop.linear_stop_line_small_jumps
#print axioms Unified.Group16Stop.linear_stop_line_small_jumps
