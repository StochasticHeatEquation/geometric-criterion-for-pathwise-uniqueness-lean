import Unified.DotTakeover.G04Laplace.G04GeneralRateR4
open MeasureTheory Set Filter Unified SheTheorem Unified.Local16
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 500000
namespace G04.Dual.SourceR2

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {σ : Ω → WithTop ℝ≥0} {v : Paths.Field Ω} {T : ℝ≥0} {α : ℝ}

/-- Actual random stopped occupation determines measurable evaluations
for any jointly measurable nonnegative spacetime test, including the linear branch. -/
theorem occ_lintegral_meas (hv : Paths.PredictableField F.predictable v)
    (hs : IsStoppingTime F σ) (g : Ω × (ℝ × ℝ) → ℝ≥0∞) (hg : Measurable g) :
    Measurable (fun ω => ∫⁻ p, g (ω,p) ∂occ α v σ T ω) := by
  have hV : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2) :=
    hv.mono (MeasurableSpace.prod_mono (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hm : Measurable (fun z : Ω × (ℝ × ℝ) => (z.2.1.toNNReal,z.1)) :=
    measurable_snd.fst.real_toNNReal.prodMk measurable_fst
  let K (z : Ω × (ℝ × ℝ)) := ENNReal.ofReal ((v z.2.1.toNNReal z.1 z.2.2:ℝ)^α)
  have hK : Measurable K :=
    ((measurable_coe_nnreal_real.comp (hV.comp (hm.prodMk measurable_snd.snd))).pow_const α).ennreal_ofReal
  have hstop : MeasurableSet {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 (endTime T σ p.2)} := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time
    have eq : {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 (endTime T σ p.2)} =
        {p : ℝ≥0 × Ω | 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ σ p.2} ∩
        {p : ℝ≥0 × Ω | p.1 ≤ T} := by
      ext p
      exact Recovery.Core.closed_interval T p.1 (σ p.2) _ (coe_end T σ p.2)
    rw [eq]
    exact (SheTheorem.predictable_le_ambient F) _ ((SheTheorem.predictable_stochasticInterval hs).inter
      (measurableSet_le ht measurable_const))
  let S : Set (Ω × (ℝ × ℝ)) := {z | z.2.1 ∈ Ioc (0:ℝ) (endTime T σ z.1:ℝ)}
  have hS : MeasurableSet S := by
    have eq : S = (fun z : Ω × (ℝ × ℝ) => (z.2.1.toNNReal,z.1)) ⁻¹'
        {p : ℝ≥0 × Ω | p.1 ∈ Ioc 0 (endTime T σ p.2)} := by
      ext z
      change (0 < z.2.1 ∧ z.2.1 ≤ (endTime T σ z.1:ℝ)) ↔
        (0 < z.2.1.toNNReal ∧ z.2.1.toNNReal ≤ endTime T σ z.1)
      exact (Real.toNNReal_pos).symm.and Real.toNNReal_le_iff_le_coe.symm
    rw [eq]
    exact hm hstop
  have hprod : Measurable (S.indicator (fun z => K z * g z)) := (hK.mul hg).indicator hS
  have he : (fun ω => ∫⁻ p, g (ω,p) ∂occ α v σ T ω) =
    fun ω => ∫⁻ p, S.indicator (fun z => K z * g z) (ω,p) ∂volume.prod volume := by
    funext ω
    have hω : Measurable (fun p : ℝ × ℝ => K (ω,p)) := hK.comp measurable_prodMk_left
    have hgω : Measurable (fun p : ℝ × ℝ => g (ω,p)) := hg.comp measurable_prodMk_left
    unfold occ
    rw [lintegral_withDensity_eq_lintegral_mul _ hω hgω,← lintegral_indicator
      (measurableSet_Ioc.prod MeasurableSet.univ)]
    apply lintegral_congr
    intro p
    by_cases hp : p.1 ∈ Ioc (0:ℝ) (endTime T σ ω:ℝ)
    · have h1 : p ∈ Ioc (0:ℝ) (endTime T σ ω:ℝ) ×ˢ (univ:Set ℝ) := ⟨hp,trivial⟩
      have h2 : (ω,p) ∈ S := hp
      rw [indicator_of_mem h1,indicator_of_mem h2]
      rfl
    · have h1 : p ∉ Ioc (0:ℝ) (endTime T σ ω:ℝ) ×ˢ (univ:Set ℝ) := fun h => hp h.1
      have h2 : (ω,p) ∉ S := hp
      rw [indicator_of_notMem h1,indicator_of_notMem h2]
  rw [he]
  exact hprod.lintegral_prod_right'

end G04.Dual.SourceR2
#print axioms G04.Dual.SourceR2.occ_lintegral_meas
