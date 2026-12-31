import Unified.TailInterface
import Unified.StopGrid
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

noncomputable section
open MeasureTheory Set Filter Unified.Tail
open scoped NNReal ENNReal Topology
namespace SHEG14.StoppedSquare
variable {Ω E : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {M : ℝ≥0 → Ω → E}

def increment (r : ℝ≥0) (M : ℝ≥0 → Ω → E) (t : ℝ≥0) (ω : Ω) :=
    M t ω - M (min r t) ω

theorem increment_adapted (ha : Adapted F M) (r : ℝ≥0) :
    Adapted F (increment r M) := fun t =>
  (ha t).sub ((ha (min r t)).mono (F.mono (min_le_right ..)) le_rfl)

theorem increment_cadlag (hc : ∀ ω, IsCadlag (fun t => M t ω)) (r : ℝ≥0) (ω : Ω) :
    IsCadlag (fun t => increment r M t ω) :=
  (hc ω).sub (cadlag_min (hc ω) r)

theorem maximum_eq_peak (r T : ℝ≥0) (M : ℝ≥0 → Ω → E) :
    maximum r T M = peak (size (increment r M)) T := by
  rw [← maximum_after M r T]
  funext ω
  have hz : ∀ t ≤ r, increment r M t ω = 0 := by
    intro t ht
    simp [increment,min_eq_right ht]
  change maximum r T (increment r M) ω = _
  simp only [maximum,hz r le_rfl,sub_zero,peak,size]
  apply le_antisymm
  · exact iSup₂_le fun s hs => le_iSup₂_of_le _ (Real.toNNReal_le_iff_le_coe.mpr hs.2) le_rfl
  · refine iSup₂_le fun s hs => ?_
    rcases le_total s r with h|h
    · simp [hz s h]
    · exact le_iSup₂_of_le (s:ℝ) ⟨h,hs⟩ (by simp)

private theorem read_capped {d : Ω → ℝ≥0} (hd : (range d).Countable)
    (he : ∀ s, MeasurableSet[F s] {ω | d ω = s}) (hx : Adapted F M) (t : ℝ≥0) :
    Measurable[F t] (fun ω => M (min (d ω) t) ω) := by
  let : MeasurableSpace Ω := F t
  let A := range d ∩ Iio t
  have hc : A.Countable := hd.mono inter_subset_left
  have hm (s : ℝ≥0) (hs : s ∈ A) : MeasurableSet {ω | d ω = s} :=
    F.mono (show s < t from hs.2).le _ (he s)
  intro B hB
  have hset : (fun ω => M (min (d ω) t) ω) ⁻¹' B =
      (⋃ s ∈ A, {ω | d ω = s} ∩ M s ⁻¹' B) ∪
      ((⋃ s ∈ A, {ω | d ω = s})ᶜ ∩ M t ⁻¹' B) := by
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

/-- Stopping a càdlàg adapted process at the common finite energy time
preserves adaptedness, using right dyadic grid approximation. -/
theorem stopped_adapted (ha : Adapted F M) (hc : ∀ ω, IsCadlag (fun t => M t ω))
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    Adapted F (fun t ω => M (min (τ ω) t) ω) := by
  have hg (s : ℝ≥0) : MeasurableSet[F s] (univ ∩ {ω | τ ω ≤ s}) := by
    simpa only [univ_inter,WithTop.coe_le_coe] using hτ s
  obtain ⟨d,hd,hu,ht,he⟩ := Unified.Tail.grid_exists hτ hg
  simp only [univ_inter] at he
  intro t
  let : MeasurableSpace Ω := F t
  refine measurable_of_tendsto_metrizable (f := fun n ω => M (min (d n ω) t) ω)
    (fun n => read_capped (m:=m) (F:=F) (hd n) (he n) ha t) (tendsto_pi_nhds.mpr fun ω => ?_)
  apply (continuousWithinAt_Ioi_iff_Ici.mp ((hc ω).isRightContinuous _)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨(ht ω).min tendsto_const_nhds,
      Eventually.of_forall fun n => min_le_min (hu n ω) le_rfl⟩)
end SHEG14.StoppedSquare
#print axioms SHEG14.StoppedSquare.increment_adapted
#print axioms SHEG14.StoppedSquare.maximum_eq_peak
#print axioms SHEG14.StoppedSquare.stopped_adapted
