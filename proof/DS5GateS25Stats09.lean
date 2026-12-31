import DS5GateS25Order09
import DS5GateS25Cut09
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
set_option maxHeartbeats 6700000
set_option synthInstance.maxHeartbeats 320000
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

open DS5.Box DS5.Freeze DS5.Accepted
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open DotCM.Mix (restore outputBound)
variable {G : Filtration ℝ≥0 m} {Q H K₀ A₀ q c U k : ℝ}

theorem real_statistics (p : Trial P G Q H (k+1/2) K₀ A₀ h)
    (hh : 0 < h) (h₀ : F 0 = G (p.t-h.toNNReal)) (h₁ : F 1 = G p.t)
    (hγ : 1/i.val ≤ γ) (hγ' : γ < 1) (hj : i.val*γ < q) (hq : q < i.val)
    (a : Fixed i.val) (sol : MarkedRandom D a γ g X u)
    (readable : Readable P F g u) (he : 0 < ε) (ha : spaceBox ⊆ a.A) (sh : Raise D ε θ)
    (endpt : ∀ z, X 1 z = focus h k p.x (Y p.t z))
    {g' : Ω → State}
    (heq : ∀ᵐ z ∂P, z ∈ active p → ∀ t, X t z = (f (g' z,fullArray D .all z)).val t)
    (ms : Measurable (Mass.marked D ε a.ξ γ (rule (read f) g' (fullArray D .all))))
    (hs : Mass.Bounds P F q c U (fun z =>
      (Mass.marked D ε a.ξ γ (rule (read f) g' (fullArray D .all)) z).real Mass.B)) :
    ∃ δ : Ω → State, Measurable[G p.t] δ ∧
      (∀ᵐ z ∂P, 0 < p.w z → Y p.t (θ z) = Y p.t z + δ z) ∧ Snapshot p δ ∧
      Statistics p δ q c
        (outputBound (Pair.price 1 i.val γ q (Pair.jumpK i q)) (ENNReal.ofReal U)) := by
  have hv : MeasurableSet[F 0] (active p) := by rw [h₀]; exact active_meas p
  have diff' := cut_diff a sol readable he ha sh hv
  have ord := edited_order a (cut_random a hv sol) sh diff'
  have hn := (div_nonneg zero_le_one (zero_lt_one.trans i.property.1).le).trans hγ
  obtain ⟨mS,J,M,e,j,k',weak,split⟩ := marked_response a hn hγ'.le diff' ord
  have hpq : 1 < q := ((div_le_iff₀' (zero_lt_one.trans i.property.1)).mp hγ).trans_lt hj
  have same := cut_read D ε a.ξ γ sol.data heq
  obtain ⟨supp,eq,mom⟩ := cut_moment hpq ms (mark_carrier D ε a.ξ γ _)
    (ae_of_all _ (Mass.marked_finite D ε a.ξ γ _)) hs mS same
  let Z := inc (cutX (active p) X) (fun t z => cutX (active p) X t (θ z))
  let δ := fun z => lift h k p.x (Z 1 z)
  have scale : ∀ᵐ z ∂P, (δ z).toMeasure = restore h (k+1/2) p.x (Z 1 z).toMeasure :=
    ae_of_all _ fun _ => rfl
  have mZ : Measurable[F 1] (Z 1) := e.adapted 1
  have fS := ae_of_all P (Mass.marked_finite D ε a.ξ γ (cutU (active p) u))
  refine ⟨δ,(lift_meas h k p.x).comp (mZ.mono h₁.le le_rfl),?_,
    snapshot_of_restore (G:=F) (Y:=Z) (p:=p) hh h₁.le mZ scale,?_⟩
  · filter_upwards [split,cut_preserved hv sh] with z hz h' hp
    have hz' := hz 1 le_rfl
    have mem : z ∈ active p := hp
    exact lift_difference hh
      (by rw [cutX,indicator_of_mem mem,endpt])
      (by rw [cutX,indicator_of_mem (h'.mpr mem),endpt]) hz'
  exact marked_statistics (p:=p) (D:=D) h₀ hh hγ hγ' hj hq
    (e.data fS mom) j k' weak supp hs eq scale

#print axioms real_statistics
end DS5.Gate09
