import Unified.Theory10.MassRead
import Unified.Theory10.BoundClass

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R2
open Unified Unified.Theory10
open Classical

/-- A single insertion on the open input strip. In particular a time at
infinity never contributes, even though untopA is total. -/
def timedMass
    (T : ℝ≥0) (τ : WithTop ℝ≥0) (μ : FiniteMeasure ℝ) : FiniteMeasure (ℝ≥0 × ℝ) :=
  if τ < (T : WithTop ℝ≥0) then μ.map (Prod.mk τ.untopA) else 0

def emittedMass
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (T : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω) :
    FiniteMeasure (ℝ≥0 × ℝ) :=
  (ξ ω).map (Prod.mk 0) + ∑ i, timedMass T (I.time i ω) (I.mass i ω)

theorem timed_mass_past
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {τ : Ω → WithTop ℝ≥0} (hτ : IsStoppingTime F τ) {μ : Ω → FiniteMeasure ℝ}
    (hμ : Measurable[hτ.measurableSpace] μ) (T s : ℝ≥0)
    {a : Set (ℝ≥0 × ℝ)} (ha : MeasurableSet a) :
    Measurable[F s] (fun ω => (timedMass T (τ ω) (μ ω)).toMeasure
      (a ∩ {z | z.1 ≤ s})) := by
  let f := a.indicator (1 : (ℝ≥0 × ℝ) → ℝ)
  have hf : Measurable f := measurable_const.indicator ha
  let X := fun ω => if τ ω < (T : WithTop ℝ≥0) then massRead f (τ ω).untopA (μ ω) else 0
  have hx : Measurable[hτ.measurableSpace] X :=
    Measurable.ite (measurableSet_lt hτ.measurable measurable_const)
      ((massRead_meas hf).comp (hτ.measurable.untopA.prodMk hμ)) measurable_const
  convert (stopped_read_meas hτ hx s).ennreal_ofReal using 1
  funext ω
  by_cases ht : τ ω < (T : WithTop ℝ≥0)
  · have hc : ((τ ω).untopA : WithTop ℝ≥0) = τ ω := by
      have hn := ht.trans (WithTop.coe_lt_top T)
      rw [WithTop.untopA_eq_untop hn.ne,WithTop.coe_untop]
    have hm : Measurable (Prod.mk (τ ω).untopA : ℝ → ℝ≥0 × ℝ) := measurable_prodMk_left
    rw [timedMass,ite_eq_left ht,FiniteMeasure.toMeasure_map,
      Measure.map_apply hm (ha.inter (measurableSet_le measurable_fst measurable_const))]
    have hd : (τ ω).untopA ≤ s ↔ τ ω ≤ (s : WithTop ℝ≥0) := by
      rw [← WithTop.coe_le_coe,hc]
    by_cases hs : τ ω ≤ (s : WithTop ℝ≥0)
    · rw [ite_eq_left hs]
      have he : Prod.mk (τ ω).untopA ⁻¹' (a ∩ {z | z.1 ≤ s}) = Prod.mk (τ ω).untopA ⁻¹' a := by
        ext y
        simp [hd.mpr hs]
      have hi : massRead f (τ ω).untopA (μ ω) =
          (μ ω).toMeasure.real (Prod.mk (τ ω).untopA ⁻¹' a) := by
        rw [← integral_indicator_one (hm ha)]
        unfold massRead
        apply integral_congr_ae
        filter_upwards with y
        by_cases hy : ((τ ω).untopA,y) ∈ a <;> simp [f,hy]
      simp only [he,X,ite_eq_left ht,hi]
      exact (ofReal_measureReal (measure_ne_top (μ ω).toMeasure _)).symm
    have he : Prod.mk (τ ω).untopA ⁻¹' (a ∩ {z | z.1 ≤ s}) = ∅ := by
      exact Set.eq_empty_iff_forall_notMem.mpr fun _ hy => hs (hd.mp hy.2)
    rw [he,measure_empty,ite_eq_right hs,ENNReal.ofReal_zero]
  rw [timedMass,ite_eq_right ht]
  have hx0 : X ω = 0 := ite_eq_right ht
  rw [hx0,ite_self,ENNReal.ofReal_zero]
  rfl

/-- On a deterministic horizon, every past restriction of the finite
space-time input measure is measurable at its own time. -/
theorem emitted_mass_past
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[F 0] ξ)
    (I : Inserts F n) (T s : ℝ≥0) (a : Set (ℝ≥0 × ℝ)) (ha : MeasurableSet a) :
    Measurable[F s] (fun ω => (emittedMass T ξ I ω).toMeasure (a ∩ {z | z.1 ≤ s})) := by
  have h : Measurable[F s] (fun ω => (ξ ω).toMeasure) :=
    (hξ.mono (F.mono (show (0:ℝ≥0) ≤ s from bot_le)) le_rfl).subtypeVal
  have e : MeasurableSet (a ∩ {z | z.1 ≤ s}) :=
    ha.inter (measurableSet_le measurable_fst measurable_const)
  have hm : Measurable (Prod.mk (0:ℝ≥0) : ℝ → ℝ≥0 × ℝ) := measurable_prodMk_left
  simp only [emittedMass,FiniteMeasure.toMeasure_add,FiniteMeasure.toMeasure_sum,
    Measure.add_apply,FiniteMeasure.toMeasure_map,Measure.map_apply hm e,sum_apply]
  exact ((Measure.measurable_coe (hm e)).comp h).add
    (Finset.measurable_fun_sum _ fun i _ => timed_mass_past (I.stop i) (I.known i) T s ha)

/-- A bounded test of the input measure uses exactly the strict past.
The omitted endpoint will be added to the post-noise state. -/
theorem emitted_mass_read
    {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {n : ℕ} (T : ℝ≥0) (ξ : Ω → FiniteMeasure ℝ) (I : Inserts F n) (ω : Ω)
    {f : ℝ≥0 × ℝ → ℝ} (hf : BTest f) :
    (∫ p, f p ∂(emittedMass T ξ I ω).toMeasure) =
      massRead f 0 (ξ ω) + ∑ i, if I.time i ω < (T : WithTop ℝ≥0)
        then massRead f (I.time i ω).untopA (I.mass i ω) else 0 := by
  obtain ⟨hm,B,hb⟩ := hf
  have hi (μ : FiniteMeasure (ℝ≥0 × ℝ)) : Integrable f μ.toMeasure :=
    (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb)
  let ν := fun i => timedMass T (I.time i ω) (I.mass i ω)
  have hz : (∫ p, f p ∂(∑ i, ν i).toMeasure) = ∑ i, ∫ p, f p ∂(ν i).toMeasure := by
    rw [FiniteMeasure.toMeasure_sum]
    exact integral_finsetSum_measure fun i _ => hi (ν i)
  have h (t : ℝ≥0) (μ : FiniteMeasure ℝ) :
      (∫ p, f p ∂(μ.map (Prod.mk t)).toMeasure) = massRead f t μ := by
    rw [FiniteMeasure.toMeasure_map]
    exact integral_map measurable_prodMk_left.aemeasurable hm.aestronglyMeasurable
  rw [emittedMass,FiniteMeasure.toMeasure_add,integral_add_measure (hi _) (hi _),hz,h]
  refine congrArg (_ + ·) (Finset.sum_congr rfl ?_)
  intro i _
  dsimp only [ν,timedMass]
  split
  · exact h _ _
  simp

end SHEUnified.R2
