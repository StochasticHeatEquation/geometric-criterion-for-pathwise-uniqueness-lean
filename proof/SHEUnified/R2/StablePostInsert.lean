import SHEUnified.R2.StrictInserts
import SHEUnified.R2.StablePair

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10 Unified.Stable
open Classical

theorem strict_past_read
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} {T : ℝ≥0} (A : Option (ℝ × ℝ)) (ξ : Ω → FiniteMeasure ℝ)
    (I : Inserts F n) (s : ℝ≥0) (ω : Ω)
    (hsupp : ∀ i, I.time i ω = (s : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ spatialDomain A)
    (φ : ℝ → ℝ) (hm : Measurable φ) (B : ℝ) (hb : ∀ x, ‖φ x‖ ≤ B) :
    givenStart (T := T) A ξ (.inserted .empty I) s φ ω =
      givenStart (T := T) A ξ
        (.inserted .empty (strictPastInserts I (isStoppingTime_const F s))) s φ ω +
      ∫ x, φ x ∂(impulseAt I ω s).toMeasure := by
  have hi (μ : FiniteMeasure ℝ) : Integrable φ μ.toMeasure :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  have hz : (s : WithTop ℝ≥0).untopA = s :=
    WithTop.untopA_eq_untop (show (s : WithTop ℝ≥0) ≠ ⊤ from WithTop.coe_ne_top)
  let M (i : Fin n) := if (s : WithTop ℝ≥0) = I.time i ω then I.mass i ω else 0
  have he : (∫ x, φ x ∂(impulseAt I ω s).toMeasure) = ∑ i, ∫ x, φ x ∂(M i).toMeasure := by
    change (∫ x, φ x ∂(∑ i, M i).toMeasure) = _
    rw [FiniteMeasure.toMeasure_sum]
    exact integral_finsetSum_measure fun i _ => hi (M i)
  simp only [givenStart,givenValue,Pi.add_apply,impulseRead]
  rw [he,add_assoc,← Finset.sum_add_distrib]
  apply congrArg (startRead ξ (stableTest A s φ) ω + ·)
  apply Finset.sum_congr rfl
  intro i _
  -- Both lists keep the same stopping times. Use one decision at each time.
  let R (r : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) : ℝ :=
    if r ≤ (s : WithTop ℝ≥0) then impulseTest (stableTest A s φ) r μ else 0
  change R (I.time i ω) (I.mass i ω) =
    R (I.time i ω) (({w | I.time i w < (s : WithTop ℝ≥0)} : Set Ω).indicator (I.mass i) ω) +
      ∫ x, φ x ∂(M i).toMeasure
  have absent (hn : (s : WithTop ℝ≥0) ≠ I.time i ω) :
      (∫ x, φ x ∂(M i).toMeasure) = 0 := by
    have hM : M i = 0 := ite_eq_right hn
    rw [hM]
    simp
  rcases lt_trichotomy (I.time i ω) (s : WithTop ℝ≥0) with h|h|h
  · rw [indicator_of_mem (show ω ∈ {w | I.time i w < (s : WithTop ℝ≥0)} from h),
      absent h.ne',add_zero]
  · have hh : (∫ x, stableTest A s φ (s,x) ∂(I.mass i ω).toMeasure) =
        ∫ x, φ x ∂(I.mass i ω).toMeasure := by
      apply integral_congr_ae
      filter_upwards [hsupp i h] with x hx
      rw [stable_test_identity,indicator_of_mem hx]
    have hM : M i = I.mass i ω := ite_eq_left h.symm
    have at_cut (μ : FiniteMeasure ℝ) :
        R (s : WithTop ℝ≥0) μ = massRead (stableTest A s φ) s μ := by
      have hR : R (s : WithTop ℝ≥0) μ =
          impulseTest (stableTest A s φ) (s : WithTop ℝ≥0) μ := ite_eq_left le_rfl
      rw [hR,impulseTest,hz]
    have hm0 : massRead (stableTest A s φ) s 0 = 0 := by simp [massRead]
    rw [indicator_of_notMem (show ω ∉ {w | I.time i w < (s : WithTop ℝ≥0)} from not_lt.mpr h.ge),
      hM,h,at_cut,at_cut,hm0,zero_add]
    exact hh
  · have unseen (μ : FiniteMeasure ℝ) : R (I.time i ω) μ = 0 := ite_eq_right h.not_ge
    rw [unseen,unseen,absent h.ne,add_zero]

/-- The state computed using the strict past already includes all the
noise at s. The original terminal state is obtained by adding one whole
batch as a finite measure. -/
theorem stable_post_insert
    {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F)
    {T s : ℝ≥0} (hs : s ≤ T) {A : Option (ℝ × ℝ)} {ξ : Ω → FiniteMeasure ℝ}
    {n : ℕ} (I : Inserts F n) {c u w : ℝ≥0 → Ω → ℝ → ℝ}
    {Y Z : ℝ≥0 → Ω → FiniteMeasure ℝ}
    (hsupp : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T : WithTop ℝ≥0) →
      ∀ᵐ x ∂(I.mass i ω).toMeasure, x ∈ spatialDomain A)
    (hy : StableEvolution D A T c u ξ (.inserted .empty I) Y)
    (hz : StableEvolution D A T c w ξ
      (.inserted .empty (strictPastInserts I (isStoppingTime_const F s))) Z) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂box s univ, u p.1 ω p.2 = w p.1 ω p.2) ∧
    Y s =ᵐ[P] fun ω => Z s ω + impulseAt I ω s := by
  have hfull := hz.2.1
  have hw : HorizonFull D (stableHeat A) s univ c w
      (givenField (T := T) A ξ (.inserted .empty I)) := by
    obtain ⟨X,hX,he⟩ := hfull.2.2 s hs
    refine ⟨hfull.1,hfull.2.1.mono (fun _ h => h.mono_measure (box_mono hs _)),X,hX,?_⟩
    filter_upwards [he] with ω h
    rw [Conv.spaceTime_eq] at h ⊢
    filter_upwards [h,ae_restrict_mem (measurable_fst measurableSet_Ioc)] with p hp hle
    have ht : p.1.toNNReal ≤ s := by
      have hle' : p.1 ≤ (s : ℝ) := hle.2
      simpa using Real.toNNReal_mono hle'
    rw [strict_past_input (T := T) A ξ I (isStoppingTime_const F s) ω p
      (WithTop.coe_le_coe.mpr ht)]
    exact hp
  have hEq := hy.2.2.2.2.2 s hs w hw
  refine ⟨hEq.1,hEq.2 s le_rfl _ ?_⟩
  intro φ hm B hb
  obtain ⟨J,hj,hr⟩ := (hz.2.2.2.2.1 s hs).1 φ hm B hb
  refine ⟨J,hj,?_⟩
  have hi (μ : FiniteMeasure ℝ) : Integrable φ μ.toMeasure :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  filter_upwards [hr,hsupp] with ω h hs'
  have he := strict_past_read (T := T) A ξ I s ω
    (fun i he => hs' i (he.le.trans (WithTop.coe_le_coe.mpr hs))) φ hm B hb
  have add : evaluate (fun x => Z s x + impulseAt I x s) φ ω =
      evaluate (Z s) φ ω + ∫ x, φ x ∂(impulseAt I ω s).toMeasure := by
    simp only [evaluate,Unified.Gaussian.pair,FiniteMeasure.toMeasure_add]
    exact integral_add_measure (hi _) (hi _)
  rw [add,h,he,add_right_comm]

end SHEUnified.R2
