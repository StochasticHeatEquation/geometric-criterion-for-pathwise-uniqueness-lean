import Unified.Theory14.SourceBlocks

open MeasureTheory ProbabilityTheory Set Unified.Stable Unified.Theory14.Dual
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Source

variable {δ : Measure Point} [SigmaFinite δ] {B C : Set Point}

def slice (B : Set Point) (ω : Cloud) := (rain ω).restrict B

theorem slice_meas (B : Set Point) (mb : MeasurableSet B) : Measurable (slice B) := by
  apply Measure.measurable_of_measurable_coe
  intro U hU
  simp_rw [slice,Measure.restrict_apply hU]
  exact rain_meas _ (hU.inter mb)

abbrev Pieces (δ : Measure Point) (B : Set Point) := {U : Patch δ // U.carrier ⊆ B}

def observe (δ : Measure Point) (B : Set Point) (i : Pieces δ B) (ω : Cloud) :=
  rain ω i.val.carrier

theorem slice_from_finite (mb : MeasurableSet B) :
    Measurable[⨆ s, finiteReads (observe δ B) s] (slice B) := by
  classical
  let : MeasurableSpace Cloud := ⨆ s, finiteReads (observe δ B) s
  have ho (i : Pieces δ B) : Measurable (observe δ B i) := by
    let s : Finset (Pieces δ B) := {i}
    have h : Measurable (fun ω (j : s) => observe δ B j ω) :=
      Measurable.of_comap_le (le_iSup (finiteReads (observe δ B)) s)
    exact (measurable_pi_apply (⟨i,Finset.mem_singleton_self _⟩ : s)).comp h
  apply Measure.measurable_of_measurable_coe
  intro U hU
  let S (n : ℕ) := (U ∩ B) ∩ spanningSets δ n
  have hs : Monotone S := fun _ _ hn => inter_subset_inter_right _ (monotone_spanningSets δ hn)
  have he (ω : Cloud) : slice B ω U = ⨆ n, rain ω (S n) := by
    rw [slice,Measure.restrict_apply hU,← hs.measure_iUnion]
    simp [S,← inter_iUnion]
  simp_rw [he]
  exact Measurable.iSup fun n =>
    ho ⟨⟨S n,(hU.inter mb).inter (measurableSet_spanningSets _ _),
      ne_top_of_le_ne_top (measure_spanningSets_lt_top δ n).ne
        (measure_mono inter_subset_right)⟩,fun _ hp => hp.1.2⟩

theorem slice_independent (δ : Measure Point) [SigmaFinite δ]
    (mb : MeasurableSet B) (mc : MeasurableSet C) (hd : Disjoint B C) :
    IndepFun (slice B) (slice C) (cloudLaw δ) := by
  refine indep_of_indep_of_le (readsIndependent (f := observe δ B) (g := observe δ C)
    (fun i => rain_meas _ i.val.measurable) (fun i => rain_meas _ i.val.measurable) ?_)
    (slice_from_finite mb).comap_le (slice_from_finite mc).comap_le
  intro s t
  let A (i : s) := i.val.val
  let D (j : t) := j.val.val
  have h := separate_vectors A D (fun i j => hd.mono i.val.property j.val.property)
  have ma : Measurable (fun f : s → ℝ => fun i => ENNReal.ofReal (f i)) := by fun_prop
  have md : Measurable (fun f : t → ℝ => fun i => ENNReal.ofReal (f i)) := by fun_prop
  apply (h.comp ma md).congr
  · filter_upwards [ae_all_iff.mpr (fun i => tally_version (A i))] with ω hw
    funext i
    change ENNReal.ofReal (tally (A i) ω) = rain ω (A i).carrier
    rw [hw]; simp
  · filter_upwards [ae_all_iff.mpr (fun j => tally_version (D j))] with ω hw
    funext j
    change ENNReal.ofReal (tally (D j) ω) = rain ω (D j).carrier
    rw [hw]; simp

end Unified.Theory14.Source
