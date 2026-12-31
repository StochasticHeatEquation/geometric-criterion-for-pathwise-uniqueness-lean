import Unified.Local16.TimeSimple
import Mathlib.Topology.Order.IsLUB

/-! Ordered enumeration by the cumulative counting measure. The crossing
is counted at its own time, including when it equals the terminal time. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

def arrival (ρ : Measure ℝ≥0) (n : ℕ) :=
  sInf {t | ((n+1 : ℕ) : ℝ≥0∞) ≤ ρ (Iic t)}

theorem arrival_le {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] {n : ℕ} {T : ℝ≥0}
    (h : ((n+1 : ℕ) : ℝ≥0∞) ≤ ρ (Iic T)) (t : ℝ≥0) :
    arrival ρ n ≤ t ↔ ((n+1 : ℕ) : ℝ≥0∞) ≤ ρ (Iic t) := by
  let S := {r | ((n+1 : ℕ) : ℝ≥0∞) ≤ ρ (Iic r)}
  have hs : S.Nonempty := ⟨T,h⟩
  have hg : IsGLB S (arrival ρ n) := isGLB_csInf hs ⟨0,fun _ _ => bot_le⟩
  refine ⟨fun ht => ?_,fun ht => hg.1 ht⟩
  obtain ⟨q,hq,hlo,hl,hmem⟩ := hg.exists_seq_antitone_tendsto hs
  have he : (⋂ k, Iic (q k)) = Iic (arrival ρ n) := by
    ext x
    rw [mem_iInter,mem_Iic]
    exact ⟨fun hx => ge_of_tendsto hl (Eventually.of_forall hx),fun hx k => hx.trans (hlo k)⟩
  refine le_trans ?_ (measure_mono (Iic_subset_Iic.mpr ht))
  rw [← he]
  exact ge_of_tendsto (tendsto_measure_iInter_atTop
    (fun _ => measurableSet_Iic.nullMeasurableSet)
    (fun _ _ h => Iic_subset_Iic.mpr (hq h)) ⟨0,measure_ne_top _ _⟩)
      (Eventually.of_forall hmem)

theorem rank_iff {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] {T : ℝ≥0}
    (hT : ρ (Iic T) = ρ univ) (n : ℕ) (t : ℝ≥0) :
    ((n+1 : ℕ) : ℝ≥0∞) ≤ ρ (Iic T) ∧ arrival ρ n ≤ t ↔
      ((n+1 : ℕ) : ℝ≥0∞) ≤ ρ (Iic t) := by
  refine ⟨fun h => (arrival_le h.1 t).mp h.2,fun h => ?_⟩
  have hn := h.trans (measure_mono (subset_univ _))
  rw [← hT] at hn
  exact ⟨hn,(arrival_le hn t).mpr h⟩

def enumerate (ρ : Measure ℝ≥0) (T : ℝ≥0) (n : ℕ) : Measure ℝ≥0 :=
  if ((n+1 : ℕ) : ℝ≥0∞) ≤ ρ (Iic T) then Measure.dirac (arrival ρ n) else 0

theorem enumerate_eq {ρ : Measure ℝ≥0} [IsFiniteMeasure ρ] {T : ℝ≥0}
    (hT : ρ (Iic T) = ρ univ) (hn : ∀ t, ∃ k : ℕ, ρ (Iic t) = k) :
    ρ = Measure.sum (enumerate ρ T) := by
  apply Measure.ext_of_Iic
  intro t
  obtain ⟨k,hk⟩ := hn t
  rw [Measure.sum_apply _ measurableSet_Iic]
  have he (n : ℕ) : enumerate ρ T n (Iic t) = if n < k then 1 else 0 := by
    have hr := rank_iff hT n t
    rw [hk,Nat.cast_le] at hr
    by_cases h : n < k
    · obtain ⟨h₁,h₂⟩ := hr.mpr h
      rw [enumerate,ite_eq_left h₁,Measure.dirac_apply' _ measurableSet_Iic,
        indicator_of_mem (show arrival ρ n ∈ Iic t from h₂),ite_eq_left h]
      rfl
    · rw [ite_eq_right h,enumerate]
      split_ifs with h₁
      · rw [Measure.dirac_apply' _ measurableSet_Iic,
          indicator_of_notMem (show arrival ρ n ∉ Iic t from fun h₂ => h (hr.mp ⟨h₁,h₂⟩))]
      · rfl
  simp_rw [he]
  rw [tsum_eq_sum (s := Finset.range k) (fun n hn => ite_eq_right
    (show ¬ n < k from mt Finset.mem_range.mpr hn)),hk]
  refine Eq.trans (show (k : ℝ≥0∞) = ∑ _i ∈ Finset.range k, (1 : ℝ≥0∞) by simp) ?_
  exact Finset.sum_congr rfl fun _ h => (ite_eq_left (Finset.mem_range.mp h)).symm

end Unified.Local16
