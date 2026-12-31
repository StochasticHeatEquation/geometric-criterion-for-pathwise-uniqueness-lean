import DS5GateS25Limits09
import SHEUnified.R2.StablePair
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

open SHEClosed.Actual (amplitude_pred)
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2
open Unified.Tail (component)
def ratio25 (a : Fixed i.val) (γ : ℝ) (u v : Paths.Field Ω) : ScalarField Ω :=
  fun t z y => diff (SHEClosed.Actual.amplitude a.scheme γ u) (SHEClosed.Actual.amplitude a.scheme γ v) t z y / diff u v t z y

theorem ratio25_mul (a : Fixed i.val) (hγ : 0 ≤ γ) (hl : γ ≤ 1) (t : ℝ≥0) (z : Ω) (y : ℝ) :
    ratio25 a γ u v t z y * diff u v t z y =
      diff (SHEClosed.Actual.amplitude a.scheme γ u) (SHEClosed.Actual.amplitude a.scheme γ v) t z y := by
  have hb := Unified.Local16.Strong.amplitude_lip (u:=v) (v:=u) a hγ hl t z y
  change |diff (SHEClosed.Actual.amplitude a.scheme γ u) (SHEClosed.Actual.amplitude a.scheme γ v) t z y| ≤
    a.lip γ * |diff u v t z y| at hb
  unfold ratio25
  by_cases h : diff u v t z y = 0
  · rw [h,abs_zero,mul_zero,abs_nonpos_iff] at hb
    rw [h,mul_zero,hb]
  exact div_mul_cancel₀ _ h

theorem ratio25_bound (a : Fixed i.val) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (t : ℝ≥0) (z : Ω) (y : ℝ) :
    ‖ratio25 a γ u v t z y‖ ≤ a.lip γ := by
  rw [Real.norm_eq_abs,ratio25,abs_div]
  by_cases h : diff u v t z y = 0
  · rw [h,abs_zero,div_zero]
    exact mul_nonneg hγ (Real.rpow_nonneg a.pos.le _)
  exact (div_le_iff₀ (abs_pos.mpr h)).mpr (Unified.Local16.Strong.amplitude_lip (u:=v) (v:=u) a hγ hl t z y)

theorem ratio25_multiplier (a : Fixed i.val) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) :
    Multiplier F a.A (ratio25 a γ u v) (a.lip γ) := by
  refine ⟨?_,mul_nonneg hγ (Real.rpow_nonneg a.pos.le _),ratio25_bound a hγ hl,?_⟩
  · exact Measurable.div
      (Measurable.sub (amplitude_pred a.scheme γ hv).coe_nnreal_real
        (amplitude_pred a.scheme γ hu).coe_nnreal_real)
      (Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real)
  intro _ _ y hy
  simp [ratio25,diff,SHEClosed.Actual.amplitude,Fixed.scheme,hy]


theorem ratio25_nonneg (a : Fixed i.val) (hn : 0 ≤ γ) (t : ℝ≥0) (z : Ω) (y : ℝ) :
    0 ≤ ratio25 a γ u v t z y := by
  have mono (U V : Paths.Field Ω) (h : U t z y ≤ V t z y) :
      SHEClosed.Actual.amplitude a.scheme γ U t z y ≤
      SHEClosed.Actual.amplitude a.scheme γ V t z y := by
    by_cases hy : y ∈ a.A
    · simp only [SHEClosed.Actual.amplitude,Fixed.scheme,if_pos hy]
      exact Real.toNNReal_mono (sub_le_sub
        (Real.rpow_le_rpow (add_nonneg (U t z y).coe_nonneg a.pos.le)
          (add_le_add_left (NNReal.coe_le_coe.mpr h) _) hn) le_rfl)
    simp [SHEClosed.Actual.amplitude,Fixed.scheme,hy]
  rcases le_total (u t z y) (v t z y) with h|h
  · exact div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr (mono u v h)))
      (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h))
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr (mono v u h)))
    (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h))

theorem free_jump (a : Fixed i.val) (hn : 0 ≤ γ) (hl : γ ≤ 1) {M : ℝ≥0 → Ω → Conv.Space}
    (j : Tail.Jump Conv.basis D (Pair.heat 1 (markGap a.A a.ξ γ u θ)) 0 1 univ M) :
    let v := fun t z => u t (θ z)
    Tail.Jump Conv.basis D (drive (stableHeat none) 1 (ratio25 a γ u v) (diff u v))
      0 1 (bandSet univ (Ioi 0)) M := by
  intro v
  rw [markGap_eq (i:=i) a hn] at j
  refine ⟨j.1,j.2.1,fun n => ?_⟩
  convert j.2.2 n using 1
  funext p
  by_cases hp : p.2.1 ∈ Ioc (0:ℝ≥0) 1
  · by_cases hz : 0 < p.2.2.2
    · simp [markedSlice,bandSet,hp,hz,component,drive,hp.1,ratio25_mul a hn hl,Pair.heat,
        stableHeat,freeHeat,v]
    simp [markedSlice,bandSet,hp,hz,max_eq_right (not_lt.mp hz)]
  simp [markedSlice,hp]

#print axioms ratio25_mul
#print axioms ratio25_bound
#print axioms ratio25_multiplier
#print axioms ratio25_nonneg
#print axioms free_jump
end DS5.Gate09
