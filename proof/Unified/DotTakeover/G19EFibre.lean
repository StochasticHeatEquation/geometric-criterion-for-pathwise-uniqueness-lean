import Actual.PoissonSource
import Unified.PoissonIntegral
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Stable
open SHEClosed.Actual.Tight
open scoped NNReal ENNReal Topology ProbabilityTheory
noncomputable section
namespace SHEUnified.Group19.B50
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Stable.Index}
  {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
  {J : Filtration ℝ≥0 l}
  {E : Type*} [e : MeasurableSpace E] {Y : Ω → E} {Z : Λ → E}
  {C : Type*} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  {cloud : Ω → C} {rain : C → Measure Point}

open TopologicalSpace Function
variable (D : MarkedPRM a P F)

/-- A factorial moment of the actual PRM count, with an outer-probability
bound for the unmodified point measure. -/
theorem double_bound (A : Window a) :
    P {w | 1 < D.N w A.carrier} ≤ (intensity a A.carrier)^2 := by
  let f (w : Ω) := (D.count A w : ℝ)^2 - (D.count A w : ℝ)
  obtain ⟨hm,h₁,h₂⟩ := D.count_moments A
  have hi : Integrable f P := hm.integrable_sq.sub (hm.integrable one_le_two)
  have h0 : 0 ≤ᵐ[P] f := by
    filter_upwards with w
    change 0 ≤ (D.count A w : ℝ)^2 - (D.count A w : ℝ)
    rcases Nat.eq_zero_or_pos (D.count A w) with h|h
    · simp [h]
    have h' : (1:ℝ) ≤ (D.count A w:ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h.ne')
    nlinarith
  have he : (∫ w, f w ∂P) = ((intensity a A.carrier).toReal)^2 := by
    unfold f
    rw [integral_sub hm.integrable_sq (hm.integrable one_le_two), h₂,h₁]
    simp [measureReal_def]
  have hu := mul_meas_ge_le_integral_of_nonneg h0 hi 1
  rw [one_mul,he] at hu
  refine le_trans (measure_mono_ae (t:={w | 1 ≤ f w}) ?_) ?_
  · filter_upwards [D.version A] with w hw h
    change 1 < D.N w A.carrier at h
    rw [hw] at h
    have hx : 1 < D.count A w := by exact_mod_cast h
    have hx' : (2:ℝ) ≤ (D.count A w:ℝ) := by
      exact_mod_cast (show 2 ≤ D.count A w from hx)
    change 1 ≤ (D.count A w : ℝ)^2 - (D.count A w : ℝ)
    nlinarith
  rw [← ENNReal.toReal_le_toReal (measure_ne_top P _) (ENNReal.pow_ne_top A.finite),
    ENNReal.toReal_pow]
  exact hu

/-- A deterministic countable partition with arbitrarily small intensity.
It depends only on time, even for a window with an irregular space section. -/
theorem time_partition (A : Window a) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    ∃ S : ℕ → Set ℝ≥0, (∀ n, MeasurableSet (S n)) ∧ Pairwise (Disjoint on S) ∧
      (⋃ n, S n) = univ ∧ ∀ n, intensity a (Prod.fst ⁻¹' S n ∩ A.carrier) ≤ δ := by
  classical
  let ν := ((intensity a).restrict A.carrier).map Prod.fst
  letI : IsFiniteMeasure ((intensity a).restrict A.carrier) :=
    isFiniteMeasure_restrict.mpr A.finite
  have hv (U : Set ℝ≥0) (hu : MeasurableSet U) :
      ν U = intensity a (Prod.fst ⁻¹' U ∩ A.carrier) := by
    unfold ν
    rw [Measure.map_apply measurable_fst hu,
      Measure.restrict_apply (measurable_fst hu)]
  have hh (t : ℝ≥0) : ν {t} = 0 := by
    rw [hv _ (measurableSet_singleton t)]
    exact measure_mono_null inter_subset_left (time_fibre_null a t)
  let B := {U ∈ countableBasis ℝ≥0 | ν U < δ}
  have cover (t : ℝ≥0) : ∃ U ∈ B, t ∈ U := by
    obtain ⟨V,hV,ho,hf⟩ := Set.exists_isOpen_lt_of_lt {t} δ ((hh t).trans_lt hδ)
    obtain ⟨U,hu,ht,hs⟩ :=
      (isBasis_countableBasis ℝ≥0).exists_subset_of_mem_open (hV (mem_singleton t)) ho
    exact ⟨U,⟨hu,(measure_mono hs).trans_lt hf⟩,ht⟩
  obtain ⟨U,hu,_⟩ := cover 0
  obtain ⟨V,hV⟩ := ((countable_countableBasis ℝ≥0).mono
    (show B ⊆ countableBasis ℝ≥0 from fun _ h => h.1)).exists_eq_range ⟨U,hu⟩
  have h (n : ℕ) : V n ∈ B := by rw [hV]; exact mem_range_self n
  have hm (n : ℕ) : MeasurableSet (V n) := (isOpen_of_mem_countableBasis (h n).1).measurableSet
  refine ⟨disjointed V,MeasurableSet.disjointed hm,disjoint_disjointed V,?_,?_⟩
  · rw [iUnion_disjointed]
    refine eq_univ_of_forall fun t => ?_
    obtain ⟨W,hw,ht⟩ := cover t
    rw [hV] at hw
    obtain ⟨n,rfl⟩ := hw
    exact mem_iUnion.mpr ⟨n,ht⟩
  intro n
  rw [← hv _ (MeasurableSet.disjointed hm n)]
  exact (measure_mono (disjointed_le V n)).trans (h n).2.le

theorem fibre_outer (A : Window a) {δ : ℝ≥0∞} (hδ : 0 < δ) :
    P {w | ∃ t : ℝ≥0, 1 < D.N w ({p : Point | p.1 = t} ∩ A.carrier)}
      ≤ δ * intensity a A.carrier := by
  obtain ⟨S,hs,hd,hc,hδ'⟩ := time_partition A hδ
  let U (n : ℕ) : Window a :=
    ⟨Prod.fst ⁻¹' S n ∩ A.carrier,(measurable_fst (hs n)).inter A.measurable,
      ne_top_of_le_ne_top A.finite (measure_mono inter_subset_right)⟩
  have hdis : Pairwise (Disjoint on fun n => (U n).carrier) := by
    intro i j hij
    exact Set.disjoint_left.mpr fun p hp hq => Set.disjoint_left.mp (hd hij) hp.1 hq.1
  have hc' : (⋃ n, (U n).carrier) = A.carrier := by
    simp only [U,← iUnion_inter,← preimage_iUnion,hc,preimage_univ,univ_inter]
  let bad (n : ℕ) := {w | 1 < D.N w (U n).carrier}
  refine le_trans (measure_mono (t:=⋃ n, bad n) ?_) ((measure_iUnion_le bad).trans ?_)
  · rintro w ⟨t,ht⟩
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show t ∈ ⋃ n, S n by rw [hc]; exact mem_univ _)
    refine mem_iUnion.mpr ⟨n,ht.trans_le (measure_mono ?_)⟩
    exact fun p hp => ⟨show p.1 ∈ S n from (show p.1 = t from hp.1).symm ▸ hn,hp.2⟩
  have hsum : intensity a A.carrier = ∑' n, intensity a (U n).carrier := by
    exact (congrArg (intensity a) hc'.symm).trans
      (measure_iUnion hdis (fun n => (U n).measurable))
  rw [hsum,← ENNReal.tsum_mul_left]
  refine ENNReal.tsum_le_tsum fun n => (double_bound D (U n)).trans ?_
  rw [sq]
  exact mul_le_mul_left (hδ' n) _

theorem simple_time (A : Window a) :
    ∀ᵐ w ∂P, ∀ t : ℝ≥0, D.N w ({p : Point | p.1 = t} ∩ A.carrier) ≤ 1 := by
  let δ (n : ℕ) := ENNReal.ofReal ((1/2:ℝ)^n)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [δ,ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one
        (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num : (1:ℝ)/2 < 1))
  have ht := ENNReal.Tendsto.mul_const hδ (Or.inr A.finite)
  rw [zero_mul] at ht
  have he := ge_of_tendsto ht (Eventually.of_forall fun n =>
    fibre_outer D A (δ:=δ n) (ENNReal.ofReal_pos.mpr (by positivity)))
  rw [ae_iff]
  simpa only [not_forall,not_le] using nonpos_iff_eq_zero.mp he

end SHEUnified.Group19.B50
end

#check @SHEUnified.Group19.B50.double_bound
#print axioms SHEUnified.Group19.B50.double_bound
#check @SHEUnified.Group19.B50.time_partition
#print axioms SHEUnified.Group19.B50.time_partition
#check @SHEUnified.Group19.B50.fibre_outer
#print axioms SHEUnified.Group19.B50.fibre_outer
#check @SHEUnified.Group19.B50.simple_time
#print axioms SHEUnified.Group19.B50.simple_time
