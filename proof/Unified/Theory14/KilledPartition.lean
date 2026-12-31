import Unified.Theory14.KilledIntegral

noncomputable section
open MeasureTheory Set Filter Topology Metric Unified.Theory14.Dual
open scoped NNReal ENNReal
namespace Unified.Theory14.Killed


open Unified.Theory14.Candidates

variable {D : Finset ℤ} (L : Model D)

/-- All interior candidates are breakpoints, whether accepted or not. -/
def Between (w : List Tag) (s t : ℝ≥0) := ∀ p ∈ w, p.2.1 ∉ Ioo s t

theorem subdivide {w : List Tag} {P : ℝ≥0 → ℝ≥0 → Prop}
    (base : ∀ t, P t t)
    (single : ∀ s t, s < t → Between w s t → P s t)
    (join : ∀ s r t, s < r → r < t → P s r → P r t → P s t)
    {a b : ℝ≥0} (hab : a ≤ b) : P a b := by
  have aux (v : List Tag) (s t : ℝ≥0) (hst : s ≤ t)
      (cover : ∀ p ∈ w, p.2.1 ∈ Ioo s t → p ∈ v) : P s t := by
    induction v generalizing s t with
    | nil =>
      rcases hst.eq_or_lt with rfl | h
      · exact base _
      · exact single s t h (fun p hp hr => List.not_mem_nil (cover p hp hr))
    | cons q v ih =>
      by_cases h : q.2.1 ∈ Ioo s t
      · apply join s q.2.1 t h.1 h.2
        · refine ih s _ h.1.le fun p hp hr => ?_
          exact (List.mem_cons.mp (cover p hp ⟨hr.1,hr.2.trans h.2⟩)).resolve_left
            (by rintro rfl; exact lt_irrefl _ hr.2)
        · refine ih _ t h.2.le fun p hp hr => ?_
          exact (List.mem_cons.mp (cover p hp ⟨h.1.trans hr.1,hr.2⟩)).resolve_left
            (by rintro rfl; exact lt_irrefl _ hr.1)
      · refine ih s t hst fun p hp hr => ?_
        exact (List.mem_cons.mp (cover p hp hr)).resolve_left (by rintro rfl; exact h hr)
  exact aux w a b hab (fun _ h _ => h)

variable {w : List Tag} {s t : ℝ≥0}

theorem Between.prefix (h : Between w s t) (hs : s < t) : prior t w = through s w := by
  apply List.filter_congr
  intro p hp
  apply decide_eq_decide.mpr
  exact ⟨fun ht => le_of_not_gt fun hl => h p hp ⟨hl,ht⟩,fun hl => hl.trans_lt hs⟩

theorem Between.fixed (h : Between w s t) {r : ℝ≥0} (hr : r ∈ Ioo s t) :
    through r w = through s w := by
  apply List.filter_congr
  intro p hp
  apply decide_eq_decide.mpr
  exact ⟨fun ht => le_of_not_gt fun hl => h p hp ⟨hl,ht.trans_lt hr.2⟩,
    fun hl => hl.trans hr.1.le⟩

def Increment (g : ℝ → ℝ) (s t : ℝ≥0) (x y : ℝ) : Prop :=
  IntervalIntegrable g volume (s : ℝ) (t : ℝ) ∧
    y = x + ∫ u in (s : ℝ)..(t : ℝ), g u

theorem Increment.from_cont {g k : ℝ → ℝ} {x y : ℝ}
    (hst : s ≤ t) (hc : Continuous k)
    (he : ∀ r ∈ Ioo (s : ℝ) (t : ℝ), g r = k r)
    (hy : y = x + ∫ r in (s : ℝ)..(t : ℝ), k r) : Increment g s t x y := by
  have hl := NNReal.coe_le_coe.mpr hst
  constructor
  · rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hl]
    exact (hc.integrableOn_Icc.mono_set Ioo_subset_Icc_self).congr_fun
      (fun r hr => (he r hr).symm) measurableSet_Ioo
  · have h : EqOn g k (uIoo (s : ℝ) (t : ℝ)) := by
      rw [uIoo_of_le hl]
      exact fun _ hr => he _ hr
    rwa [intervalIntegral.integral_congr_uIoo h]

theorem Increment.join {r : ℝ≥0} {g : ℝ → ℝ} {x y z : ℝ}
    (h : Increment g s r x y) (h' : Increment g r t y z) : Increment g s t x z := by
  refine ⟨h.1.trans h'.1,?_⟩
  rw [h'.2,h.2,add_assoc,intervalIntegral.integral_add_adjacent_intervals h.1 h'.1]
end Unified.Theory14.Killed
