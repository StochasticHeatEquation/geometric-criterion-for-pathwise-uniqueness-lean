import DS5GateRows09
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable
open Group17.StableArray (fullArray futureArray)
open Group17.StableArray (startQ stopQ)
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open DS5.Accepted (marked_reg)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DS5.Gate09
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State} {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData} {g : Ω → State}

open Unified.Gaussian Unified.Mild SHEG14.SignedMild
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.Box (branch output)
open DS5.Edited (Change Past step impulse test regular_test)
open DS5.First (loc site old present τ)
open scoped Classical
variable {D : MarkedPRM i P F} {A : Set ℝ} {ε : ℝ} {θ : Ω → Ω}
    {C : Set Ω} {τ' : Ω → ℝ≥0}
open Unified.Theory15.AfterCut (slab)
open SHEUnified.Group11
open Unified.Theory10 Unified.Couple.Lip
open scoped RealInnerProductSpace
variable {v : Paths.Field Ω} {Y : Paths.Process Ω} {b : ℝ≥0 → Ω → ℝ → ℝ}
    {S : Ω → FiniteMeasure (ℝ≥0 × ℝ)}

open DS5.Peak DS5.Box
open SHEUnified.Group22.PathReader (leftDensity predictable_density_from_path)

theorem left_match_box (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v)
    (hl : Paths.RepresentsLeft P X u) (hr : Paths.RepresentsLeft P X v) :
    ∀ᵐ p ∂P.prod area, fld u p = fld v p := by
  have mu := field_meas hu
  have mv := field_meas hv
  have h : ∀ᵐ r ∂tv.prod (P.prod xv),
      fld u (r.2.1,r.1,r.2.2) = fld v (r.2.1,r.1,r.2.2) := by
    have m1 : Measurable (fun r : ℝ≥0 × Ω × ℝ => (r.2.1,r.1,r.2.2)) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (mu.comp m1) (mv.comp m1))).mpr ?_
    filter_upwards [ae_left hl,ae_left hr] with t a b
    have m2 : Measurable (fun r : Ω × ℝ => (r.1,t,r.2)) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (mu.comp m2) (mv.comp m2))).mpr ?_
    filter_upwards [a,b] with ω a' b'
    have eq := (withDensity_eq_iff_of_sigmaFinite (in_slice mu t ω).aemeasurable
      (in_slice mv t ω).aemeasurable).mp (a'.symm.trans b')
    apply ae_restrict_of_ae
    filter_upwards [eq] with x hx
    exact congrArg NNReal.toReal (ENNReal.coe_injective hx)
  have mp := ((MeasurePreserving.id tv).prod
    (Measure.measurePreserving_swap (μ:=xv) (ν:=P))).comp
    (measurePreserving_prodAssoc tv xv P)
  exact Measure.measurePreserving_swap.quasiMeasurePreserving.ae (mp.quasiMeasurePreserving.ae h)

theorem match_first (D : MarkedPRM i P F) (ε : ℝ)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v)
    (hl : Paths.RepresentsLeft P X u) (hr : Paths.RepresentsLeft P X v) :
    let V := markBox i ε
    ∀ᵐ z ∂P, z ∈ present D V →
      u (τ D V z) z (loc D V z) = v (τ D V z) z (loc D V z) := by
  intro V
  let a := fun z => |fld u z - fld v z|
  have ma : MarkedPredictable F (lifted a) :=
    by
      let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
      exact ((predict hu).sub (predict hv)).abs
  have az : ∀ᵐ z ∂P.prod area, a z = 0 :=
    (left_match_box hu hv hl hr).mono fun z hz => by simp [a,hz]
  have ai : Integrable a (P.prod area) :=
    (integrable_const (0:ℝ)).congr (EventuallyEq.symm az)
  have li := lift_int i ε ma.measurable ai
  obtain ⟨ri,ci,ce⟩ := First.campbell D V (window_end i ε) ma li
  have cz : ∀ᵐ z ∂P, First.cost D V (1/2) (lifted a) z = 0 := by
    filter_upwards [li.prod_right_ae,Measure.ae_ae_of_ae_prod az] with z hi he
    have iz := full_read i ε a z
    rw [mean,integral_eq_zero_of_ae he,mul_zero,mul_zero] at iz
    have eq := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (fun _ => abs_nonneg _)) hi).mp iz
    apply integral_eq_zero_of_ae
    exact ae_mono (Measure.restrict_mono inter_subset_left le_rfl) eq
  have iz : (∫ z, First.read D V (lifted a) z ∂P) = 0 := by
    have k := integral_congr_ae ce
    rw [integral_condExp (F.le 0),integral_condExp (F.le 0)] at k
    exact k.trans (integral_eq_zero_of_ae cz)
  have pos : 0 ≤ᵐ[P] First.read D V (lifted a) :=
    ae_of_all _ (fun z => Set.indicator_nonneg (fun _ _ => abs_nonneg _) _)
  filter_upwards [(integral_eq_zero_iff_of_nonneg_ae pos ri).mp iz] with z hz h
  rw [First.read,indicator_of_mem h] at hz
  exact NNReal.coe_injective (sub_eq_zero.mp (abs_eq_zero.mp hz))

theorem actual_site (D : MarkedPRM i P F) (ε : ℝ)
    (l : Shift.RandomPaths P F i.val g X u) :
    let V := markBox i ε
    ∀ᵐ z ∂P, z ∈ present D V →
      u (τ D V z) z (loc D V z) = leftDensity X (τ D V z) z (loc D V z) := by
  obtain ⟨hv,hr,_⟩ := predictable_density_from_path l.adapted l.cadlag
    (l.leftDensity.mono fun z hz => by rw [hz]; exact withDensity_absolutelyContinuous _ _)
  exact match_first D ε l.predictable hv l.leftDensity hr

#print axioms left_match_box
#print axioms match_first
#print axioms actual_site
end DS5.Gate09
