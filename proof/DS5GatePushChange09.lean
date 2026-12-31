import DS5GatePushFirst09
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
open DS5.Push
open DS5.Config (Sample probLaw driver)
variable {t : ℝ≥0} {x : ℝ}


theorem physical_active (i : Stable.Index) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x : ℝ) (he : 0 < ε) :
    let J := normalizedMarks (driver i) (t-h.toNNReal) (Real.toNNReal_pos.mpr hh) x
    let b := Push.upper i t x ε h he hh
    ∀ᵐ z ∂probLaw i, z ∈ b.active ↔ z ∈ branch J ε := by
  intro J b
  let W := Push.cell i t x ε h hh
  let V := markBox i ε
  let d := h ^ (3/(2*i.val))
  have hd : 0 < d := Real.rpow_pos_of_pos hh _
  have ed : Jump.markUnit i h.toNNReal = d := by
    rw [Jump.markUnit,Real.coe_toNNReal _ hh.le]
  filter_upwards [physical_site (driver i) ht hh x ε] with z hz
  change (z ∈ present (driver i) W ∧ Marks.cdf i ε ((site (driver i) W z).2.2 / d) < 1/2) ↔
    (z ∈ present J V ∧ Marks.cdf i ε (old J V z) < 1/2)
  rw [show present J V = present (driver i) W from physical_present _ ht hh x ε]
  by_cases h : z ∈ present (driver i) W
  · rw [hz h]
    simp only [restorePoint,ed,mul_div_cancel_left₀ _ hd.ne',old,J,V]
  simp only [h,false_and]

theorem real_editor (i : Stable.Index) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x : ℝ) (he : 0 < ε) :
    let s := t-h.toNNReal
    let J := normalizedMarks (driver i) s (Real.toNNReal_pos.mpr hh) x
    let b := Push.upper i t x ε h he hh
    PhysicalChange (driver i) s (Real.toNNReal_pos.mpr hh) x ε b.transform ∧
    (∀ᵐ z ∂probLaw i, z ∉ branch J ε → b.transform z = z) := by
  intro s J b
  let W := Push.cell i t x ε h hh
  let V := markBox i ε
  let d := h ^ (3/(2*i.val))
  have hd : 0 < d := Real.rpow_pos_of_pos hh _
  have ed : Jump.markUnit i h.toNNReal = d := by
    rw [Jump.markUnit,Real.coe_toNNReal _ hh.le]
  have eq := (Config.N_preserving i).quasiMeasurePreserving.ae b.replacement
  have act := physical_active i ht hh x he
  constructor
  · filter_upwards [eq,act,physical_site (driver i) ht hh x ε,First.first_at (driver i) W]
      with z hq ha hs hf hc
    have hb : z ∈ b.active := ha.mpr hc
    have hp : z ∈ present (driver i) W := hb.1
    have moved : (driver i).N (b.transform z) =
        First.replace ((driver i).N z) (site (driver i) W z) (b.φ (site (driver i) W z)) := hq.2 hb
    have id := First.replace_id (p:=site (driver i) W z) (N:=(driver i).N z)
      (hf hp).2.2.2 (b.φ (site (driver i) W z))
    rw [moved,hs hp] 
    rw [hs hp] at id
    refine id.trans ?_
    congr 2
    change Push.shift i ε d (restorePoint s h.toNNReal x i (site J V z)) =
      restorePoint s h.toNNReal x i (τ J V z,loc J V z,output J ε z)
    simp only [Push.shift,Push.bump,restorePoint,ed,mul_div_cancel_left₀ _ hd.ne',output,old,
      τ,loc,mul_comm,V]
  filter_upwards [eq,act] with z hq ha hn
  exact hq.1 (mt ha.mp hn)

theorem actual_raise (i : Stable.Index) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x : ℝ) (he : 0 < ε) :
    Raise (normalizedMarks (driver i) (t-h.toNNReal) (Real.toNNReal_pos.mpr hh) x) ε
      (Push.upper i t x ε h he hh).transform := by
  let b := Push.upper i t x ε h he hh
  let W := Push.cell i t x ε h hh
  have rate : b.rate := stream_price W (T:=times t h) (X:=spaces x h)
    (d:=h^(3/(2*i.val))) rfl he (Real.rpow_pos_of_pos hh _)
  have tr := b.trace rate
  obtain ⟨sh,fix⟩ := real_editor i ht hh x he
  have old := Edited.past_from_counts (Config.canonical i) (Trace.qmp tr)
    (physical_change_full (driver i) _ _ x he sh fix)
  exact raise_of_physical _ _ _ _ he sh fix (Trace.qmp tr) (Trace.causal tr) old

#print axioms physical_active
#print axioms real_editor
#print axioms actual_raise
end DS5.Gate09
