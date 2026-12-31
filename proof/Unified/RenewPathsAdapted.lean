import Unified.MildShift
import Unified.StopGrid
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {X : Paths.Process Ω}


private theorem limit_measure {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    (hm : ∀ n, Measurable (X n))
    (ht : ∀ ω, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) : Measurable Y := by
  have hbc (f : BoundedContinuousFunction ℝ ℝ≥0) :
      Measurable (fun ω => ∫⁻ x, (f x : ℝ≥0∞) ∂(Y ω : Measure ℝ)) := by
    refine measurable_of_tendsto_metrizable
      (f := fun n ω => ∫⁻ x, (f x : ℝ≥0∞) ∂(X n ω : Measure ℝ)) (fun n => ?_)
        (tendsto_pi_nhds.mpr fun ω => ?_)
    · exact (Measure.measurable_lintegral f.continuous.measurable.coe_nnreal_ennreal).comp
        (measurable_subtypeVal.comp (hm n))
    · exact ((FiniteMeasure.continuous_lintegral_boundedContinuousFunction f).tendsto _).comp (ht ω)
  have hcl (s : Set ℝ) (hs : IsClosed s) : Measurable (fun ω => (Y ω : Measure ℝ) s) := by
    have hp (n : ℕ) : (0:ℝ) < 1 / (n+1) := by positivity
    exact measurable_of_tendsto_metrizable (fun n => hbc (thickenedIndicator (hp n) s))
      (tendsto_pi_nhds.mpr fun ω => tendsto_lintegral_thickenedIndicator_of_isClosed
        (Y ω : Measure ℝ) hs (δs := fun n => (1:ℝ)/(n+1)) hp tendsto_one_div_add_atTop_nhds_zero_nat)
  have hm' : Measurable (fun ω => (Y ω : Measure ℝ)) :=
    Measurable.measure_of_isPiSystem (BorelSpace.measurable_eq.trans borel_eq_generateFrom_isClosed)
      isPiSystem_isClosed hcl (hcl univ isClosed_univ)
  exact hm'.subtype_mk

private theorem limit_ae [F.IsComplete P] {t : ℝ≥0}
    {X : ℕ → Ω → FiniteMeasure ℝ} {Y : Ω → FiniteMeasure ℝ}
    (hm : ∀ n, Measurable[F t] (X n))
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))) : Measurable[F t] Y := by
  let G := {ω | Tendsto (fun n => X n ω) atTop (𝓝 (Y ω))}
  have hG : MeasurableSet[F t] G :=
    (Filtration.IsComplete.measurableSet_of_null (μ := P)
      (show P Gᶜ = 0 from mem_ae_iff.mp ht) t).of_compl
  have hv : Measurable[F t] (G.indicator Y) := by
    let : MeasurableSpace Ω := F t
    refine limit_measure (X := fun n => G.indicator (X n)) (fun n => (hm n).indicator hG)
      (fun ω => ?_)
    by_cases hω : ω ∈ G
    · simp only [indicator_of_mem hω]
      exact hω
    · simp only [indicator_of_notMem hω]
      exact tendsto_const_nhds
  intro s hs
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (hv hs)
  filter_upwards [ht] with ω hω
  simp only [mem_preimage, indicator_of_mem (show ω ∈ G from hω)]


private theorem read_capped {d : Ω → ℝ≥0} (hd : (range d).Countable)
    (he : ∀ s, MeasurableSet[F s] {ω | d ω = s}) (hx : Adapted F X) (t : ℝ≥0) :
    Measurable[F t] (fun ω => X (min (d ω) t) ω) := by
  let : MeasurableSpace Ω := F t
  let A := range d ∩ Iio t
  have hc : A.Countable := hd.mono inter_subset_left
  have hm (s : ℝ≥0) (hs : s ∈ A) : MeasurableSet {ω | d ω = s} :=
    F.mono (show s < t from hs.2).le _ (he s)
  intro B hB
  have hset : (fun ω => X (min (d ω) t) ω) ⁻¹' B =
      (⋃ s ∈ A, {ω | d ω = s} ∩ X s ⁻¹' B) ∪
      ((⋃ s ∈ A, {ω | d ω = s})ᶜ ∩ X t ⁻¹' B) := by
    ext ω
    simp only [mem_preimage,mem_union,mem_iUnion,mem_inter_iff,mem_ofPred_eq,mem_compl_iff]
    by_cases h : d ω < t
    · have hs : d ω ∈ A := ⟨mem_range_self _,h⟩
      simp [min_eq_left h.le,hs]
    · have hs : d ω ∉ A := fun hm => h hm.2
      simp [min_eq_right (le_of_not_gt h),hs]
  rw [hset]
  exact (MeasurableSet.biUnion hc (fun s hs => (hm s hs).inter
    (F.mono (show s < t from hs.2).le _ (hx s hB)))).union
      ((MeasurableSet.biUnion hc hm).compl.inter (hx t hB))

theorem read_stopping [F.IsComplete P]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hx : Adapted F X) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)) :
    Measurable[hτ.measurableSpace] (fun ω => X (τ ω) ω) := by
  have hg (s : ℝ≥0) : MeasurableSet[F s] (univ ∩ {ω | τ ω ≤ s}) := by
    simpa only [univ_inter,WithTop.coe_le_coe] using hτ s
  obtain ⟨d,hd,hu,ht,he⟩ := Tail.grid_exists hτ hg
  simp only [univ_inter] at he
  have hm (t : ℝ≥0) : Measurable[F t] (fun ω => X (min (τ ω) t) ω) := by
    refine limit_ae (P := P) (fun n => read_capped (hd n) (he n) hx t) ?_
    filter_upwards [hc] with ω hω
    apply (continuousWithinAt_Ioi_iff_Ici.mp (hω.isRightContinuous _)).tendsto.comp
      (tendsto_nhdsWithin_iff.mpr ⟨(ht ω).min tendsto_const_nhds,
        Eventually.of_forall fun n => min_le_min (hu n ω) le_rfl⟩)
  intro B hB
  let A := (fun ω => X (τ ω) ω) ⁻¹' B
  have ha (t : ℝ≥0) : MeasurableSet[F t] (A ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ ↑t}) := by
    have heq : A ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ ↑t} =
        ((fun ω => X (min (τ ω) t) ω) ⁻¹' B) ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ ↑t} := by
      ext ω
      simp only [A,mem_inter_iff,mem_preimage,mem_ofPred_eq,WithTop.coe_le_coe]
      exact and_congr_left_iff.mpr fun h => by rw [min_eq_left h]
    rw [heq]
    exact (hm t hB).inter (hτ t)
  refine (hτ.measurableSet A).mpr ⟨?_,ha⟩
  have heq : A = ⋃ n : ℕ, A ∩ {ω | (τ ω : WithTop ℝ≥0) ≤ ↑(n:ℝ≥0)} := by
    refine Subset.antisymm (fun ω hw => ?_) (iUnion_subset fun _ => inter_subset_left)
    obtain ⟨n,hn⟩ := exists_nat_gt (τ ω)
    exact mem_iUnion.mpr ⟨n,hw,WithTop.coe_le_coe.mpr hn.le⟩
  rw [heq]
  exact MeasurableSet.iUnion fun n => le_iSup (fun s => F s) n _ (ha n)
end Unified.Shift
