import R10Sites
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open Zoom.Jump (markUnit mark_unit_pos)

open DS5.First (Good selector present site)
open SHEClosed.Actual.Tight.Series (MarkedPath)

def intervalCell (α : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) : Set Point :=
  (NNReal.toReal ⁻¹' Icc ((t:ℝ)-h+h/4) ((t:ℝ)-h+h/2)) ×ˢ
  (Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4) ×ˢ
      ((fun y => y / h^(3/(2*α.val))) ⁻¹' DS5.Marks.band ε))

theorem interval_eq (α : Stable.Index) {t : ℝ≥0} {d : ℝ} (ht : d.toNNReal ≤ t)
    (hd : 0 < d) (x : ℝ) {ε : ℝ} (he : 0 < ε) :
    intervalCell α t x ε d =
    (Gate.actualBand α (t-d.toNNReal) (Real.toNNReal_pos.mpr hd) x
      (show 1 < 1+ε by linarith)).carrier := by
  ext p
  change ((p.1:ℝ) ∈ Icc ((t:ℝ)-d+d/4) ((t:ℝ)-d+d/2) ∧
    p.2.1 ∈ Icc (x-Real.sqrt d/4) (x+Real.sqrt d/4) ∧
    p.2.2/d^(3/(2*α.val)) ∈ Icc 1 (1+ε)) ↔
    (p.1 ∈ Icc (t-d.toNNReal+d.toNNReal/4) (t-d.toNNReal+d.toNNReal/2) ∧
    p.2.1 ∈ Icc (x-Real.sqrt d.toNNReal/4) (x+Real.sqrt d.toNNReal/4) ∧
    p.2.2/(d.toNNReal:ℝ)^(3/(2*α.val)) ∈ Icc 1 (1+ε))
  simp only [mem_Icc,← NNReal.coe_le_coe,NNReal.coe_add,NNReal.coe_sub ht,
    NNReal.coe_div,NNReal.coe_ofNat,Real.coe_toNNReal _ hd.le]

def originalSwap (α : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) (θ : Sample α → Sample α) : Prop :=
  let A := intervalCell α t x ε h
  let d := h^(3/(2*α.val))
  let D := driver α
  ∀ᵐ z ∂probLaw α, let p := selector (D.N z) A
    let B := D.N z A ≠ 0 ∧ DS5.Marks.cdf α ε (p.2.2/d) < 1/2
    (¬B → D.N (θ z) = D.N z) ∧
    (B → D.N (θ z) = DS5.First.replace (D.N z) p
      (p.1,p.2.1,DS5.Marks.raiseMark α ε (p.2.2/d)*d))

theorem switch_eq (α : Stable.Index) {t : ℝ≥0} {d : ℝ} (ht : d.toNNReal ≤ t)
    (hd : 0 < d) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    {θ : Sample α → Sample α} (edit : originalSwap α t x ε d θ) :
    θ =ᵐ[probLaw α] picked (driver α) (t-d.toNNReal) (Real.toNNReal_pos.mpr hd) x
      (show 1 < 1+ε by linarith) := by
  let D := driver α
  let s := t-d.toNNReal
  let hh := Real.toNNReal_pos.mpr hd
  have hc : 1 < 1+ε := by linarith
  let W := Gate.actualBand α s hh x hc
  have unit : d^(3/(2*α.val)) = markUnit α d.toNNReal := by
    rw [markUnit,Real.coe_toNNReal _ hd.le]
  unfold originalSwap at edit
  rw [interval_eq α ht hd x he,unit] at edit
  filter_upwards [edit,DS5.First.samples D W] with z h g
  have eq := open_low_iff s hh x hc g
  by_cases hz : D.N z ∈ Gate.beforeLow α s hh x hc
  · rw [picked_in D s hh x hc hz]
    exact (h.2 (eq.mp hz)).trans (low_replace s hh x he g hz).symm
  rw [picked_out D s hh x hc hz]
  exact h.1 (mt eq.mpr hz)

theorem switch_order (α : Stable.Index) {b : Strong.Fixed α.val}
    (ha : RootAux.Admissible α.val γ) {t : ℝ≥0} {d : ℝ} (ht : d.toNNReal ≤ t)
    (hd : 0 < d) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    {Y : Paths.Process (Sample α)} {v : Paths.Field (Sample α)}
    (sol : MarkedPath (driver α) b.scheme γ μ Y v)
    {θ : Sample α → Sample α} (edit : originalSwap α t x ε d θ) :
    ∀ᵐ z ∂probLaw α, ∀ v : ℝ≥0,
      (Y (t-d.toNNReal+d.toNNReal*v) z).toMeasure ≤
      (Y (t-d.toNNReal+d.toNNReal*v) (θ z)).toMeasure := by
  filter_upwards [switch_eq α ht hd x he edit,picked_order α (b:=b) ha
    (t-d.toNNReal) (Real.toNNReal_pos.mpr hd) x (show 1 < 1+ε by linarith) sol] with z e h v
  rw [e]
  exact h _

end DotCM.Fields
#check @DotCM.Fields.interval_eq
#print axioms DotCM.Fields.interval_eq
#check @DotCM.Fields.switch_eq
#print axioms DotCM.Fields.switch_eq
#check @DotCM.Fields.switch_order
#print axioms DotCM.Fields.switch_order
