import Unified.BiasedShift.Normalized
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot RootAux

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]
  {F : Filtration ℝ≥0 mΩ} {u : Paths.Field Ω} {α : ℝ} {δ : ℝ≥0}

def prefixSet (t : ℝ≥0) := Ioc (0:ℝ) (t:ℝ) ×ˢ (univ : Set ℝ)

theorem prefixSet_meas (t : ℝ≥0) : MeasurableSet (prefixSet t) :=
  measurableSet_Ioc.prod MeasurableSet.univ

theorem accrued_indicator (t : ℝ≥0) (ω : Ω) :
    accrued α u ω t = ∫⁻ z : ℝ × ℝ, (prefixSet t).indicator (Clock.power u α ω) z := by
  unfold accrued
  rw [lintegral_indicator (prefixSet_meas t)]
  congr 1
  rw [prefixSet,Clock.spaceTime,Measure.volume_eq_prod ℝ ℝ,← Measure.prod_restrict,Measure.restrict_univ]

theorem prefixSet_mono : Monotone prefixSet := fun t T ht => prod_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht)) Subset.rfl

def approach (b T : ℝ≥0) (n : ℕ) := b + (T-b)/(n+1)

theorem approach_antitone (b T : ℝ≥0) : Antitone (approach b T) := by
  intro n m hnm
  unfold approach
  apply add_le_add_right
  have hn : (0:ℝ≥0) < (n:ℝ≥0)+1 := by positivity
  have hm : (n:ℝ≥0)+1 ≤ (m:ℝ≥0)+1 := by exact_mod_cast Nat.add_le_add_right hnm 1
  exact div_le_div_of_nonneg_left bot_le hn hm

theorem approach_le {b T : ℝ≥0} (h : b ≤ T) (n : ℕ) : approach b T n ≤ T := by
  unfold approach
  have hn : (1:ℝ≥0) ≤ (n:ℝ≥0)+1 := le_add_self
  exact (add_le_add_right (div_le_self bot_le hn) b).trans_eq (add_tsub_cancel_of_le h)

theorem approach_lt {b T : ℝ≥0} (h : b < T) (n : ℕ) : b < approach b T n := by
  unfold approach
  exact lt_add_of_pos_right b (div_pos (tsub_pos_of_lt h) (by positivity))

theorem approach_tendsto {b T : ℝ≥0} (h : b ≤ T) :
    Tendsto (fun n => (approach b T n : ℝ)) atTop (𝓝 (b:ℝ)) := by
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul ((T:ℝ)-b)
  have hh := (tendsto_const_nhds (x:= (b:ℝ)) (f:=atTop)).add ht
  convert hh using 1
  · ext n
    simp [approach, NNReal.coe_sub h,div_eq_mul_inv]
  · simp

theorem prefix_inf_indicator {b T : ℝ≥0} (h : b < T) (f : ℝ × ℝ → ℝ≥0∞) (z : ℝ × ℝ) :
    (⨅ n : ℕ, (prefixSet (approach b T n)).indicator f z) = (prefixSet b).indicator f z := by
  by_cases hz : z ∈ prefixSet b
  · have hmem : ∀ n, z ∈ prefixSet (approach b T n) := fun n => prefixSet_mono (approach_lt h n).le hz
    simp [indicator_of_mem hz, hmem]
  · rw [indicator_of_notMem hz]
    have hn : ∃ n : ℕ, z ∉ prefixSet (approach b T n) := by
      by_contra! hmem
      have hp0 : 0 < z.1 := (hmem 0).1.1
      have hle : z.1 ≤ (b:ℝ) := ge_of_tendsto' (approach_tendsto h.le) (fun n => (hmem n).1.2)
      exact hz ⟨⟨hp0,hle⟩, trivial⟩
    obtain ⟨n,hn⟩ := hn
    exact le_antisymm ((iInf_le _ n).trans_eq (indicator_of_notMem hn _)) zero_le

theorem accrued_approach {b T : ℝ≥0} (h : b < T) (ω : Ω)
    (hu : Paths.PredictableField F.predictable u) (hf : accrued α u ω T ≠ ∞) :
    accrued α u ω b = ⨅ n : ℕ, accrued α u ω (approach b T n) := by
  have hm := Clock.measurable_power hu α ω
  have hm' : ∀ n : ℕ, Measurable ((prefixSet (approach b T n)).indicator (Clock.power u α ω)) :=
    fun n => hm.indicator (prefixSet_meas _)
  have ha : Antitone (fun n : ℕ => (prefixSet (approach b T n)).indicator (Clock.power u α ω)) := by
    intro n m hnm z
    dsimp only
    by_cases hz : z ∈ prefixSet (approach b T m)
    · rw [indicator_of_mem hz,indicator_of_mem (prefixSet_mono (approach_antitone b T hnm) hz)]
    · rw [indicator_of_notMem hz]
      exact zero_le
  have hfinite : (∫⁻ z : ℝ × ℝ, (prefixSet (approach b T 0)).indicator (Clock.power u α ω) z) ≠ ∞ := by
    rw [← accrued_indicator]
    exact ne_top_of_le_ne_top hf (accrued_mono α u ω (approach_le h.le 0))
  simp_rw [accrued_indicator (α:=α) (u:=u) _ ω]
  rw [← lintegral_iInf hm' ha hfinite]
  exact lintegral_congr (fun z => (prefix_inf_indicator h _ z).symm)

theorem accrued_first_reaches (ω : Ω) (hu : Paths.PredictableField F.predictable u)
    (hf : accrued α u ω δ ≠ ∞) {m : ℝ≥0∞}
    (hh : hit δ α u m ω < δ) :
    accrued α u ω (hit δ α u m ω) = m := by
  have hc : accrued α u ω (hit δ α u m ω) ≤ m := cap_B (T:=δ) (a:=α) (v:=u) (m:=m) ω
  apply le_antisymm hc
  rw [accrued_approach hh ω hu hf]
  apply le_iInf
  intro n
  have hn : hit δ α u m ω < approach (hit δ α u m ω) δ n := approach_lt hh n
  have hd : approach (hit δ α u m ω) δ n ≤ δ := approach_le hh.le n
  rcases (first_lt (accrued_mono α u ω) _).mp hn with hfalse|⟨q,hq,hqcap⟩
  · exact (not_lt_of_ge hd hfalse).elim
  · exact hqcap.trans (accrued_mono α u ω hq.le)

end Unified.BiasedShift
