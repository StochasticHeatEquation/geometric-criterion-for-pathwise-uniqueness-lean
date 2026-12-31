import Unified.Theory10.Source
import SHEUnified.R2.RestartList
import Unified.Theory10.BoundClass

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable
open Classical

/-- The same cut is used for backward state tests and Hilbert columns.
A split only requires knowing the two restrictions of the old test. -/
theorem cut_density_value
    {s t : ℝ≥0} (hs : s ≤ t) {f g k : ℝ≥0 × ℝ → ℝ}
    (hf : BTest f) (hg : ∀ z : ℝ≥0 × ℝ, z.1 ≤ s → f z = g z)
    (hk : ∀ z : ℝ≥0 × ℝ, s < z.1 → f z = k z)
    {q : ℝ≥0 × ℝ → ℝ} (hq : Integrable q (box t univ)) :
    (∫ z, q z * f z ∂box t univ) = (∫ z, q z * g z ∂box s univ) +
      ∫ z, (if s < z.1 then q z else 0) * k z ∂box t univ := by
  let A : Set (ℝ≥0 × ℝ) := Prod.fst ⁻¹' Iic s
  have ha : MeasurableSet A := measurable_fst measurableSet_Iic
  obtain ⟨hm,B,hB⟩ := hf
  have hi := hq.mul_bdd hm.aestronglyMeasurable (ae_of_all _ hB)
  have hl : (box t univ).restrict A = box s univ := by
    have he : A ∩ (Ioc 0 t ×ˢ (univ : Set ℝ)) = Ioc 0 s ×ˢ univ := by
      ext z
      exact ⟨fun h => ⟨⟨h.2.1.1,h.1⟩,trivial⟩,fun h =>
        ⟨h.1.2,⟨h.1.1,h.1.2.trans hs⟩,trivial⟩⟩
    rw [box,Measure.restrict_restrict ha,he] <;> rfl
  rw [← integral_add_compl ha hi,hl,← integral_indicator ha.compl]
  apply congrArg₂ (· + ·)
  · apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod MeasurableSet.univ)] with z hz
    rw [hg z hz.1.2]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : s < z.1
  · rw [indicator_of_mem (show z ∈ Aᶜ from hz.not_ge),if_pos hz,hk z hz]
  rw [indicator_of_notMem (show z ∉ Aᶜ from fun h => h (le_of_not_gt hz)),if_neg hz,zero_mul]

theorem cut_mass_value
    {s : ℝ≥0} {f g : ℝ≥0 × ℝ → ℝ}
    (hg : ∀ z : ℝ≥0 × ℝ, z.1 ≤ s → f z = g z)
    (μ : FiniteMeasure ℝ) {r : ℝ≥0} (hr : r ≤ s) :
    massRead f r μ = massRead g r μ := by
  unfold massRead
  apply integral_congr_ae
  exact ae_of_all _ fun y => hg (r,y) hr


theorem cut_impulse_value
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (I : Inserts F n) (ω : Ω) {s t : ℝ≥0} (hs : s ≤ t)
    {f g k : ℝ≥0 × ℝ → ℝ}
    (hg : ∀ z : ℝ≥0 × ℝ, z.1 ≤ s → f z = g z)
    (hk : ∀ z : ℝ≥0 × ℝ, s < z.1 → f z = k z) :
    impulseRead t I (impulseTest f) ω =
      impulseRead s I (impulseTest g) ω +
        impulseRead t (afterInserts s I) (impulseTest k) ω := by
  rw [impulseRead,impulseRead,impulseRead,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hst := WithTop.coe_le_coe.mpr hs
  -- Evaluate the two time guards before reducing the filtered list's mass.
  by_cases he : I.time i ω ≤ (t : WithTop ℝ≥0)
  · have he' : (afterInserts s I).time i ω ≤ (t : WithTop ℝ≥0) := he
    rw [ite_eq_left he,ite_eq_left he']
    dsimp only [afterInserts]
    have hne : I.time i ω ≠ ⊤ := (lt_of_le_of_lt he (WithTop.coe_lt_top _)).ne
    have ht : ((I.time i ω).untopA : WithTop ℝ≥0) = I.time i ω := by
      rw [WithTop.untopA_eq_untop hne,WithTop.coe_untop]
    by_cases h : I.time i ω ≤ (s : WithTop ℝ≥0)
    · rw [ite_eq_left h,indicator_of_notMem
        (show ω ∉ {w | (s : WithTop ℝ≥0) < I.time i w} from not_lt.mpr h)]
      have hr : (I.time i ω).untopA ≤ s := WithTop.coe_le_coe.mp (ht.le.trans h)
      have hz : impulseTest k (I.time i ω) 0 = 0 := by simp [impulseTest,massRead]
      rw [hz,add_zero]
      exact cut_mass_value hg _ hr
    rw [ite_eq_right h,indicator_of_mem
      (show ω ∈ {w | (s : WithTop ℝ≥0) < I.time i w} from lt_of_not_ge h),zero_add]
    have hr : s < (I.time i ω).untopA :=
      WithTop.coe_lt_coe.mp ((lt_of_not_ge h).trans_eq ht.symm)
    unfold impulseTest massRead
    exact integral_congr_ae (ae_of_all _ fun y => hk (_,y) hr)
  have h : ¬ I.time i ω ≤ (s : WithTop ℝ≥0) := fun e => he (e.trans hst)
  have he' : ¬ (afterInserts s I).time i ω ≤ (t : WithTop ℝ≥0) := he
  rw [ite_eq_right he,ite_eq_right h,ite_eq_right he',add_zero]

end SHEUnified.R2
