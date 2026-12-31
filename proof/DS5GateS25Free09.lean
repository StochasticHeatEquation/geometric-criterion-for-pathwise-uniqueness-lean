import DS5GateS25Coeff09
import L43.SignedFixed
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

open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2
open Unified.Theory11.BandClosure
open Unified.Theory11.Signed43 (free)
open Unified.Local20.Cap (map_box embedding embed)

theorem positive_horizon (a : Fixed i.val) (hn : 0 ≤ γ) (hl : γ ≤ 1)
    (D : MarkedPRM i P F) (hu : Paths.PredictableField F.predictable u)
    (hv : Paths.PredictableField F.predictable v) {n : ℕ} (I : Inserts F n)
    (h : HorizonFull D (stableHeat none) 1 univ (ratio25 a γ u v) (diff u v)
      (givenField (T:=1) none (fun _ => 0) (.inserted .empty I))) :
    ∀ᵐ z ∂P, ∀ᵐ p ∂Clock.spaceTime 1, u p.1.toNNReal z p.2 ≤ v p.1.toNNReal z p.2 := by
  have hm := ratio25_multiplier (i:=i) a hn hl hu hv
  have ha : MeasurableSet a.A := a.interval.measurableSet
  have hb := a.bounded i.property.2
  have he : ∀ᵐ z ∂P, ∀ᵐ p ∂box 1 univ,
      0 ≤ ratio25 a γ u v p.1 z p.2 ∧ ratio25 a γ u v p.1 z p.2 ≤ a.lip γ ∧
      (p.2 ∉ a.A → ratio25 a γ u v p.1 z p.2 = 0) :=
    ae_of_all _ fun z => ae_of_all _ fun p =>
      ⟨ratio25_nonneg a hn _ _ _,le_trans (le_abs_self _)
        (by simpa only [Real.norm_eq_abs] using hm.3 p.1 z p.2),hm.4 _ _ _⟩
  obtain ⟨w,Y,k⟩ := free_evolution_of_prior D ha hb I hm.1 hm.2 he
    (show Measurable[F 0] (fun _ : Ω => (0:State)) from measurable_const)
    (fun d hd hp _ => Unified.Theory11.Signed43.free D ha hb hd hp measurable_const I)
  have eq := (k.2.2.2.2.2 1 le_rfl _ h).1
  filter_upwards [eq,k.2.2.1] with z hz hw
  rw [← map_box,embedding.ae_map_iff]
  filter_upwards [hz,hw] with p e hp
  have pos := hp.1.trans_eq e
  have hle := NNReal.coe_le_coe.mp (sub_nonneg.mp (show
      0 ≤ (v p.1 z p.2 : ℝ) - (u p.1 z p.2 : ℝ) from pos))
  simpa only [embed,Prod.map,id_eq,Real.toNNReal_coe] using hle

#print axioms positive_horizon
end DS5.Gate09
