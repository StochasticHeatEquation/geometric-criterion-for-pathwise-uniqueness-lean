import Unified.Theory12.Diagonal
import Unified.Theory12.Truncate
import Mathlib.Probability.ConditionalProbability

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

open ProbabilityTheory
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}

theorem remove_cond {E : Type*} [PseudoMetricSpace E] {X : ℕ → Ω → E} {Y : Ω → E}
    {G : ℕ → Set Ω} (hm : ∀ k, MeasurableSet (G k))
    (ht : Tendsto (fun k => P (G k)ᶜ) atTop (𝓝 0))
    (h : ∀ k, TendstoInMeasure (P[|G k]) X atTop Y) :
    TendstoInMeasure P X atTop Y := by
  intro ε hε
  apply ENNReal.tendsto_nhds_zero.mpr
  intro δ hδ
  have hp := ENNReal.half_pos hδ.ne'
  obtain ⟨k,hk⟩ := (ENNReal.tendsto_nhds_zero.mp ht _ hp).exists
  filter_upwards [ENNReal.tendsto_nhds_zero.mp (h k ε hε) _ hp] with n hn
  let S := {ω | ε ≤ edist (X n ω) (Y ω)}
  have hi : P (G k ∩ S) ≤ δ / 2 := by
    rw [← cond_mul_eq_inter (hm k)]
    exact (mul_le_of_le_one_right zero_le prob_le_one).trans hn
  refine (measure_mono (show S ⊆ (G k)ᶜ ∪ (G k ∩ S) from ?_)).trans
    ((measure_union_le _ _).trans ((add_le_add hk hi).trans_eq (ENNReal.add_halves δ)))
  intro ω hw
  by_cases hω : ω ∈ G k
  · exact Or.inr ⟨hω,hw⟩
  · exact Or.inl hω

def quiet (D : Stable.MarkedPRM a P F) (W : Stable.Window a) := {ω | D.count W ω = 0}

theorem quiet_meas (D : Stable.MarkedPRM a P F) (W : Stable.Window a) :
    MeasurableSet (quiet D W) := (D.measurable W) (measurableSet_singleton 0)

theorem quiet_pos (D : Stable.MarkedPRM a P F) (W : Stable.Window a) :
    0 < P (quiet D W) := by
  rw [quiet, D.void_probability]
  exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)

theorem quiet_tail (D : Stable.MarkedPRM a P F) (W : ℕ → Stable.Window a)
    (hd : Antitone fun k => (W k).carrier) (he : (⋂ k, (W k).carrier) = ∅) :
    Tendsto (fun k => P (quiet D (W k))ᶜ) atTop (𝓝 0) := by
  have ht := tendsto_measure_iInter_atTop (μ := Stable.intensity a)
    (fun k => (W k).measurable.nullMeasurableSet) hd ⟨0, (W 0).finite⟩
  rw [he, measure_empty] at ht
  have hr := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
  rw [ENNReal.toReal_zero] at hr
  have hm := (ENNReal.continuous_sub_left (by simp : (1 : ℝ≥0∞) ≠ ∞)).continuousAt.tendsto.comp
    (ENNReal.tendsto_ofReal (hr.neg.rexp))
  simp_rw [measure_compl (quiet_meas D _) (measure_ne_top _ _), measure_univ, quiet, D.void_probability]
  simp only [Function.comp_def, neg_zero, Real.exp_zero, ENNReal.ofReal_one, tsub_self] at hm
  exact hm

def above (T : Set ℝ≥0) (B : Set ℝ) (k : ℕ) : Set Stable.Point :=
  T ×ˢ B ×ˢ Set.Ioi ((k:ℝ)+1)

def largeWindow (a : Stable.Index) {T : Set ℝ≥0} {B : Set ℝ} (hT : MeasurableSet T)
    (hB : MeasurableSet B) (ht : clockMeasure T ≠ ∞) (hb : volume B ≠ ∞) (k : ℕ) :
    Stable.Window a where
  carrier := above T B k
  measurable := hT.prod (hB.prod measurableSet_Ioi)
  finite := by
    have hi := (Stable.large_moment_iff a 0 (show 0 < (k:ℝ)+1 by positivity)).mpr
      (zero_lt_one.trans a.property.1)
    simp only [Real.rpow_zero] at hi
    have hh : Stable.marks a (Set.Ioi ((k:ℝ)+1)) < ∞ := by
      simpa using ((integrableOn_const_iff (by finiteness : ‖(1:ℝ)‖ₑ ≠ ∞)).mp hi)
    rw [above, Stable.intensity_rectangle]
    exact ENNReal.mul_ne_top ht (ENNReal.mul_ne_top hb hh.ne)

theorem remove_large (D : Stable.MarkedPRM a P F) {T : Set ℝ≥0} {B : Set ℝ}
    (hT : MeasurableSet T) (hB : MeasurableSet B) (ht : clockMeasure T ≠ ∞)
    (hb : volume B ≠ ∞) {E : Type*} [PseudoMetricSpace E] {X : ℕ → Ω → E} {Y : Ω → E}
    (h : ∀ k, TendstoInMeasure (P[|quiet D (largeWindow a hT hB ht hb k)]) X atTop Y) :
    TendstoInMeasure P X atTop Y := by
  refine remove_cond (fun k => quiet_meas D _) (quiet_tail D _ ?_ ?_) h
  · intro i j hij z hz
    exact ⟨hz.1,hz.2.1,lt_of_le_of_lt (show (i:ℝ)+1 ≤ (j:ℝ)+1 by gcongr) hz.2.2⟩
  · apply Set.eq_empty_of_forall_notMem
    intro z hz
    obtain ⟨k,hk⟩ := exists_nat_gt z.2.2
    have hh : (k:ℝ)+1 < z.2.2 := (Set.mem_iInter.mp hz k).2.2
    linarith

end Unified.Theory12
