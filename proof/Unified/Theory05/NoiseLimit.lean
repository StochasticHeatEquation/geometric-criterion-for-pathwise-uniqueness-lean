import Unified.Theory05.NoiseRead
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

abbrev prefixSet (A : NoiseSet) (n : ℕ) := window A 0 n

theorem prefix_mono (A : NoiseSet) : Monotone fun n => (prefixSet A n).carrier := by
  intro i j hij z hz
  exact ⟨hz.1,hz.2.1,hz.2.2.trans (by exact_mod_cast hij : ((i:ℝ≥0):ℝ) ≤ (j:ℝ≥0))⟩

theorem prefix_exhaust (A : NoiseSet) :
    ∀ᵐ z ∂volume, z ∈ A.carrier → ∃ n, z ∈ (prefixSet A n).carrier := by
  filter_upwards [positive_time] with z hz ha
  obtain ⟨n,hn⟩ := exists_nat_gt z.1
  exact ⟨n,ha,by simpa using lt_of_le_of_ne (A.nonnegTime _ ha) (Ne.symm hz),by simpa using hn.le⟩

theorem area_limit (A B : NoiseSet) :
    Tendsto (fun n => volume.real ((prefixSet A n).carrier ∩ (prefixSet B n).carrier))
      atTop (𝓝 (volume.real (A.carrier ∩ B.carrier))) := by
  let S := fun n => (prefixSet A n).carrier ∩ (prefixSet B n).carrier
  have hm : Monotone S := fun _ _ h => inter_subset_inter (prefix_mono A h) (prefix_mono B h)
  have he : (⋃ n, S n) =ᵐ[volume] A.carrier ∩ B.carrier := by
    filter_upwards [prefix_exhaust A,prefix_exhaust B] with z hA hB
    constructor
    · intro hz
      obtain ⟨n,hn⟩ := mem_iUnion.mp hz
      exact ⟨hn.1.1,hn.2.1⟩
    · intro hz
      obtain ⟨i,hi⟩ := hA hz.1
      obtain ⟨j,hj⟩ := hB hz.2
      exact mem_iUnion.mpr ⟨max i j,prefix_mono A (le_max_left ..) hi,
        prefix_mono B (le_max_right ..) hj⟩
  have hl := tendsto_measure_iUnion_atTop (μ := volume) hm
  rw [measure_congr he] at hl
  exact (ENNReal.tendsto_toReal (measure_ne_top_of_subset inter_subset_left A.finiteVolume)).comp hl

theorem gram_limit (B : Fin d → NoiseSet) (c : Fin d → ℝ) :
    Tendsto (fun n => gram (fun i => prefixSet (B i) n) c) atTop (𝓝 (gram B c)) :=
  tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    tendsto_const_nhds.mul (area_limit (B i) (B j))

variable (W : WhiteNoise P F)

theorem raw_projection (B : Fin d → NoiseSet) (c : Fin d → ℝ) :
    ⇑(∑ i, c i • raw W (B i)) =ᵐ[P] fun ω => ∑ i, c i * W.value (B i) ω := by
  refine (lp_mix c (fun i => raw W (B i))).trans ?_
  filter_upwards [ae_all_iff.mpr fun i => (W.secondMoment (B i)).1.coeFn_toLp] with ω hw
  exact Finset.sum_congr rfl fun i _ => congrArg (c i * ·) (hw i)

theorem subsequence (B : Fin d → NoiseSet) (c : Fin d → ℝ) :
    ∃ k : ℕ → ℕ, StrictMono k ∧ ∀ᵐ ω ∂P,
      Tendsto (fun n => ∑ i, c i * W.value (prefixSet (B i) (k n)) ω) atTop
        (𝓝 (∑ i, c i * W.value (B i) ω)) := by
  have hi (i) : Tendsto (fun n => raw W (prefixSet (B i) n)) atTop (𝓝 (raw W (B i))) :=
    (raw_charge W).exhaust (prefix_mono _) (fun _ => inter_subset_left) (prefix_exhaust _)
  have hl : Tendsto (fun n => ∑ i, c i • raw W (prefixSet (B i) n)) atTop
      (𝓝 (∑ i, c i • raw W (B i))) :=
    tendsto_finsetSum _ fun i _ => tendsto_const_nhds.smul (hi i)
  exact ((tendstoInMeasure_of_tendsto_Lp hl).congr
    (fun n => raw_projection W (fun i => prefixSet (B i) n) c)
    (raw_projection W B c)).exists_seq_tendsto_ae

#print axioms subsequence
end Noise
end Theory05.Walsh
