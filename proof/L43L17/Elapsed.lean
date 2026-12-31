import L43L17.Local
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.DotTakeover.L44
open Unified.Theory07.Killing
open Unified.Local16.Strong
variable {j : ℕ}
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

def roll (p : Origin Ω K q j) (X : ℝ≥0 → Ω → State) : Origin Ω K q j :=
  {p with tail := fun r => X (r-p.t)}

def elapsed (p : Origin Ω K q j) : Set (ℝ≥0 × ℝ) :=
  {z | z.2 ∈ p.ball (p.t+z.1)}

def initial (p : Origin Ω K q j) (z : Ω) : State := (p.δ z).restrict (p.ball p.t)

abbrev after (F : Filtration ℝ≥0 m) (s : ℝ≥0) :=
  Shift.filtration (τ := fun _ => s) (isStoppingTime_const F s)

theorem after_sub (F : Filtration ℝ≥0 m) {r s : ℝ≥0} (h : s ≤ r) :
    after F s (r-s) = F r := by
  rw [after, Shift.const,add_tsub_cancel_of_le h]

omit m in
theorem survival (p : Origin Ω K q j) {r v : ℝ≥0} (hr : r ∈ Icc p.t v) (y : ℝ) :
    FarPair.survival Wiener coord p.ball r v y =
      survive45 (elapsed p) (r-p.t) (v-p.t) y := by
  unfold FarPair.survival survive45 event45
  congr 1
  ext w
  simp only [mem_ofPred_eq,elapsed,coord]
  have hsub : v-p.t-(r-p.t) = v-r := tsub_tsub_tsub_cancel_right hr.1
  rw [hsub]
  constructor
  · intro h u hu
    have hx : r+u ≤ v := by
      rw [add_comm]
      exact (le_tsub_iff_right hr.2).mp hu
    rw [← add_assoc,add_tsub_cancel_of_le hr.1]
    simpa only [add_tsub_cancel_left] using h (r+u) ⟨le_self_add,hx⟩
  · intro h t ht
    have he := h (t-r) (tsub_le_tsub_right ht.2 r)
    rwa [← add_assoc,add_tsub_cancel_of_le hr.1,add_tsub_cancel_of_le ht.1] at he

theorem back {M : ℝ≥0 → Ω → ℝ} (hm : Martingale M (after F s) P) :
    Martingale (fun r : Icc s v => M (r.val-s)) (interval F s v) P := by
  constructor
  · intro t
    have ht := hm.stronglyAdapted (t.val-s)
    rw [after_sub F t.property.1] at ht
    exact ht
  · intro r t hrt
    have he := hm.condExp_ae_eq (tsub_le_tsub_right (show r.val ≤ t.val from hrt) s)
    rw [after_sub F r.property.1] at he
    exact he

end DS5.RealRows.Same43
