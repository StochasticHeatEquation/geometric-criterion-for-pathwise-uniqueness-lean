import DS5R16Cell
import DS5GateMarkedOutput09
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


def projectPoint (s r : ℝ≥0) (x : ℝ) (i : Stable.Index) (p : Point) :=
  Jump.rescale i r x (p.1-s,p.2)

theorem back_project (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (i : Stable.Index)
    (p : Point) (hp : s ≤ p.1) :
    restorePoint s r x i (projectPoint s r x i p) = p := by
  rcases p with ⟨t,y,z⟩
  have hu := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hr)
  simp only [projectPoint,Jump.rescale,Prod.map_apply,restorePoint,mul_div_cancel₀ _ hr.ne',
    mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ (unit_pos i hr).ne',add_tsub_cancel_of_le hp,
    add_sub_cancel] <;> congr 2 <;> ring

theorem lift_single (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (i : Stable.Index)
    (p : Point) (hp : 0 < p.1) :
    Shift.pushed s (Jump.rescale i r x ⁻¹' {p}) = {restorePoint s r x i p} := by
  ext q
  constructor
  · rw [pushed_iff]
    rintro ⟨hq,e⟩
    change projectPoint s r x i q = p at e
    rw [← e,back_project s hr x i q hq.le]
    rfl
  rintro rfl
  exact (restored_in s hr x i p hp _).mpr rfl

theorem lift_cell (i : Stable.Index) (ht : h.toNNReal ≤ t) (hh : 0 < h) (x ε : ℝ) :
    Shift.pushed (t-h.toNNReal)
      (Jump.rescale i h.toNNReal x ⁻¹' (markBox i ε).carrier) =
      (cell i t x ε h hh).carrier := by
  have hs := Real.sqrt_pos.mpr hh
  have h₀ := NNReal.coe_sub ht
  rw [Real.coe_toNNReal _ hh.le] at h₀
  ext p
  rw [pushed_iff]
  have pos (ha : (t:ℝ)-h+h/4 ≤ p.1) : t-h.toNNReal < p.1 :=
    NNReal.coe_lt_coe.mp (by rw [h₀]; linarith)
  change (_ ∧ ((↑((p.1-(t-h.toNNReal))/h.toNNReal) : ℝ) ∈ Icc ((1:ℝ)/4) (1/2)) ∧
    (p.2.1-x)/Real.sqrt h.toNNReal ∈ Icc (-(1/4):ℝ) (1/4) ∧
    p.2.2 / (h.toNNReal:ℝ)^(3/(2*i.val)) ∈ Marks.band ε) ↔
    (p.1:ℝ) ∈ Icc ((t:ℝ)-h+h/4) ((t:ℝ)-h+h/2) ∧
    p.2.1 ∈ Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4) ∧
    p.2.2 / h^(3/(2*i.val)) ∈ Marks.band ε
  simp only [NNReal.coe_div,Real.coe_toNNReal h hh.le,mem_Icc,le_div_iff₀ hh,div_le_iff₀ hh,
    le_div_iff₀ hs,div_le_iff₀ hs]
  constructor
  · rintro ⟨e,⟨a,b⟩,⟨c,d⟩,f⟩
    rw [NNReal.coe_sub e.le,h₀] at a b
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,f⟩
  rintro ⟨⟨a,b⟩,⟨c,d⟩,f⟩
  rw [NNReal.coe_sub (pos a).le,h₀]
  exact ⟨pos a,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,f⟩

#print axioms back_project
#print axioms lift_single
#print axioms lift_cell
end DS5.Gate09
