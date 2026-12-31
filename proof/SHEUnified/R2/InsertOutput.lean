import SHEUnified.R2.FreeEmission

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable Unified.Conv
open scoped Unified.Conv

def insertOutput
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (T : ℝ≥0) (I : Inserts F n) (ω : Ω) : Space :=
  ∑ i, if I.time i ω ≤ (T : WithTop ℝ≥0)
    then measureOutput T (I.time i ω).untopA (I.mass i ω) else 0

theorem insert_output_ae
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (T : ℝ≥0) (I : Inserts F n) (ω : Ω) :
    ⇑(insertOutput T I ω) =ᵐ[Clock.spaceTime T] beforeInput I 0 impulseFlow ω := by
  let W (i : Fin n) := if I.time i ω ≤ (T : WithTop ℝ≥0)
    then measureOutput T (I.time i ω).untopA (I.mass i ω) else 0
  have hm : Clock.spaceTime T ≤ (volume : Measure (ℝ × ℝ)) := by
    rw [open_clock_strip]
    exact Measure.restrict_le_self
  have ht : ∀ᵐ p ∂Clock.spaceTime T, (p.1.toNNReal : WithTop ℝ≥0) ≤ (T : WithTop ℝ≥0) := by
    rw [open_clock_strip]
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod MeasurableSet.univ)] with p hp
    exact WithTop.coe_le_coe.mpr (by simpa using Real.toNNReal_mono hp.1.2.le)
  filter_upwards [ae_mono hm (Lp.coeFn_finsetSum Finset.univ W),
    ae_all_iff.mpr (fun i => measure_output_ae T (I.time i ω).untopA (I.mass i ω)),
    ae_mono hm (Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ))),ht] with p he hx hz hp
  change (∑ i, W i : Space) p = _
  rw [he,Finset.sum_apply,beforeInput,Pi.zero_apply,Pi.zero_apply,zero_add]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [W]
  by_cases hi : I.time i ω ≤ (T : WithTop ℝ≥0)
  · have hn : I.time i ω ≠ ⊤ := (lt_of_le_of_lt hi (WithTop.coe_lt_top _)).ne
    have ht' : ((I.time i ω).untopA : WithTop ℝ≥0) = I.time i ω := by
      rw [WithTop.untopA_eq_untop hn,WithTop.coe_untop]
    have he' : (I.time i ω).untopA < p.1.toNNReal ↔ I.time i ω < (p.1.toNNReal : WithTop ℝ≥0) := by
      rw [← WithTop.coe_lt_coe,ht']
    rw [if_pos hi,hx i]
    by_cases h : I.time i ω < (p.1.toNNReal : WithTop ℝ≥0)
    · rw [if_pos (he'.mpr h),if_pos h]
      rfl
    rw [if_neg (mt he'.mp h),if_neg h]
  have hh : ¬ I.time i ω < (p.1.toNNReal : WithTop ℝ≥0) :=
    fun h => hi (h.le.trans hp)
  rw [if_neg hi,hz,Pi.zero_apply,if_neg hh]

theorem insert_output_read
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (T : ℝ≥0) (I : Inserts F n) (ω : Ω) (x : Space) :
    ⟪x,insertOutput T I ω⟫ =
      impulseRead T I (impulseTest (fun z => ⟪x,Conv.atom T z.1 z.2⟫)) ω := by
  rw [insertOutput,inner_sum,impulseRead]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : I.time i ω ≤ (T : WithTop ℝ≥0)
  · rw [if_pos hi,if_pos hi,measure_output_read]
    rfl
  rw [if_neg hi,if_neg hi,inner_zero_right]

end SHEUnified.R2

