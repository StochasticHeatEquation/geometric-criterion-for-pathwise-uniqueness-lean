import L43L17.Return
import L43L17.StableStop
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

open FarPair Unified.BridgeScale

def baseMark (G : ℝ≥0 → Ω → ℝ → ℝ) (z : Ω) (r : ℝ≥0) (y : ℝ) := G r z y

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem unmark (hp : MarkedPredictable F (mark (baseMark G))) :
    PredictableField F G := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have he : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => (p.1,p.2,(1:ℝ))) :=
    measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  unfold MarkedPredictable at hp
  simpa [PredictableField,Function.comp_def,mark,baseMark] using hp.comp he

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem mark_pred (hp : PredictableField F G) :
    MarkedPredictable F (mark (baseMark G)) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have he : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => (p.1,p.2.1)) :=
    measurable_fst.prodMk measurable_snd.fst
  unfold PredictableField at hp
  exact (hp.comp he).mul (measurable_snd.snd.max measurable_const)

omit m in
theorem shift_mark (l : ℝ≥0) (hz : G 0 = 0) :
    Shift.shifted (fun _ => l) (mark (baseMark (restore l G))) = mark (baseMark G) := by
  change mark (baseMark (Shift.shiftH (fun _ => l) (restore l G))) = _
  rw [restore_shift l hz]

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem mark_cost (l : ℝ≥0) (hz : G 0 = 0)
    (hi : LocalCost α P (mark (baseMark G))) :
    LocalCost α P (mark (baseMark (restore l G))) := by
  intro T
  filter_upwards [hi T] with z h
  rw [← shift_mark l hz,Shift.spent_shift] at h
  let f := fun x : Point => Stable.cost (mark (baseMark (restore l G)) (z,x))
  let A := {x : Point | l < x.1}
  have hm : MeasurableSet A := measurableSet_lt measurable_const measurable_fst
  have hf : f = A.indicator f := by
    funext x
    by_cases e : l < x.1
    · exact (indicator_of_mem (show x ∈ A from e) _).symm
    · rw [indicator_of_notMem (show x ∉ A from e)]
      simp [f,mark,baseMark,restore_cut l G (le_of_not_gt e),Stable.cost]
  change (∫⁻ x in {x : Point | x.1 ≤ T}, f x ∂intensity α) < ∞
  rw [hf,lintegral_indicator hm,Measure.restrict_restrict hm]
  refine lt_of_le_of_lt ?_ h
  exact lintegral_mono_set (fun x hx => ⟨hx.1,hx.2.trans le_add_self⟩)

theorem physical_mark (D : MarkedPRM α P F) (hz : G 0 = 0)
    (hi : stable45 (Shift.prm D l) G I) :
    PredictableField F (restore l G) ∧
    ∃ J, Compensated D (mark (baseMark (restore l G))) J ∧
      ∀ᵐ z ∂P, ∀ r, I r z = J (l+r) z - J l z := by
  change Compensated (Shift.prm D l) (mark (baseMark G)) I at hi
  have hp : PredictableField (after F l) G := unmark hi.predictable
  have p' := restore_pred (P:=P) hp
  obtain ⟨J,hj,_⟩ := (D.exists_compensated_iff (mark_pred p')).mpr
    (mark_cost l hz hi.localCost)
  have h := Shift.compensated_shift (τ:=fun _ => l) (E:=Shift.prm D l)
    (isStoppingTime_const F l) hj (fun _ => rfl)
  rw [shift_mark l hz] at h
  exact ⟨p',J,hj,hi.unique h⟩

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem mark_finite {D : MarkedPRM α P F} {g : Ω → ℝ≥0 → ℝ → ℝ}
    (hi : Compensated D (mark g) I) (v : ℝ≥0) :
    ∀ᵐ z ∂P, clk α g v z < ∞ := by
  filter_upwards [hi.localCost v] with z h
  unfold mark at h
  rw [spent_amplitude (H:=g) α z v (hi.predictable.measurable.comp measurable_prodMk_left)] at h
  rcases ENNReal.mul_lt_top_iff.mp h with e|e|e
  · exact e.2
  · exact False.elim ((C_pos α).ne' e)
  · unfold clk
    rw [e]; exact ENNReal.zero_lt_top

end DS5.RealRows.Same43
