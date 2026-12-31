import L43L17.Ready
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


variable {l t : ℝ≥0} {f : ℝ≥0 × ℝ → ℝ}
    {G : ℝ≥0 → Ω → ℝ → ℝ} [F.IsRightContinuous]

/-- Restore the physical time without adding an opening atom. -/
def restore (l : ℝ≥0) (G : ℝ≥0 → Ω → ℝ → ℝ) := appendAt l 0 G

omit [F.IsComplete P] [F.IsRightContinuous] in
include P in
theorem restore_pred (hp : PredictableField (after F l) G) :
    PredictableField F (restore l G) :=
  append_predictable (P:=P) (u:=0) (show PredictableField F 0 from measurable_const) hp

omit m in
theorem restore_shift (l : ℝ≥0) (hz : G 0 = 0) :
    Shift.shiftH (fun _ => l) (restore l G) = G := by
  funext r z
  change appendAt l 0 G (l+r) z = G r z
  rcases eq_or_ne r 0 with h|h
  · rw [h,add_zero,earlier 0 G le_rfl,hz]
    rfl
  · rw [after_cut l 0 G (pos_of_ne_zero h)]

omit m in
theorem restore_cut (l : ℝ≥0) (G : ℝ≥0 → Ω → ℝ → ℝ) (ht : t ≤ l) :
    restore l G t = 0 :=
  earlier 0 G ht

omit m in
theorem restore_active (G : ℝ≥0 → Ω → ℝ → ℝ) (ht : l < t) :
    restore l G t = G (t-l) := by
  simp [restore,appendAt,ht]

omit m in
theorem reading_zero : integrand45 t d u f 0 = 0 := by
  funext z y
  simp [integrand45]

omit m in
theorem restore_time (z : Ω) (y : ℝ) (ht : t ∉ Ioc l v) :
    restore l (integrand45 (v-l) d u f) t z y = 0 := by
  rcases le_or_gt t l with h|h
  · rw [restore_cut _ _ h]; rfl
  have hv : v < t := lt_of_not_ge (fun k => ht ⟨h,k⟩)
  have e : v-l < t-l := by
    rcases le_total l v with hl|hl
    · exact tsub_lt_tsub_right_of_le hl hv
    · rw [tsub_eq_zero_of_le hl]; exact tsub_pos_of_lt h
  rw [restore_active _ h]
  simp [integrand45,e.not_ge]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem restore_space {A : Calendar45}
    (h : At45 P (after F p.t) R (sealed p) (2-p.t) d u (initial p) X A (v-p.t) I)
    (z : Ω) (y : ℝ) (ht : t ∈ Ioc p.t v) (hy : y ∉ p.ball t) :
    restore p.t (integrand45 (v-p.t) d u (A.weight (v-p.t))) t z y = 0 := by
  rw [restore_active _ ht.1]
  apply h.support
  intro hm
  have e := sealed_sub p hm
  change y ∈ p.ball (p.t+(t-p.t)) at e
  rw [add_tsub_cancel_of_le ht.1.le] at e
  exact hy e

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem restore_square (l : ℝ≥0) (hz : G 0 = 0) (hi : LocallySquareIntegrable P G) :
    LocallySquareIntegrable P (restore l G) := by
  intro T
  filter_upwards [hi T] with z h
  have e := Shift.pathEnergy_shift (fun _ => l) (restore l G) T z
  rw [restore_shift l hz] at e
  rw [e] at h
  refine ne_top_of_le_ne_top h ?_
  unfold pathEnergy
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono
  intro x
  by_cases hx : x ∈ Ioc (0:ℝ) T
  · rw [indicator_of_mem hx]
    rcases le_or_gt x (l:ℝ) with ht|ht
    · have h₀ : x.toNNReal ≤ l := Real.toNNReal_le_iff_le_coe.mpr ht
      simp [spatialEnergy,restore_cut l G h₀]
    · have h₁ : x ∈ Ioc (l:ℝ) (↑(l+T):ℝ) := ⟨ht,hx.2.trans
        (NNReal.coe_le_coe.mpr (le_add_self))⟩
      rw [indicator_of_mem h₁]
  · rw [indicator_of_notMem hx]
    exact bot_le

end DS5.RealRows.Same43
