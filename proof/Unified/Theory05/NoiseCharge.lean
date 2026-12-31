import Unified.Theory05.NoiseMask

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

def Charge (X : NoiseSet → Lp ℝ 2 P) : Prop :=
  (∀ A, ‖X A‖ ^ 2 = volume.real A.carrier) ∧
  ∀ A B C : NoiseSet, Disjoint A.carrier B.carrier →
    C.carrier = A.carrier ∪ B.carrier → X C = X A + X B

variable (W : WhiteNoise P F)

theorem raw_charge : Charge (raw W) :=
  ⟨norm_raw W,W.value_union_L2⟩

theorem obs_charge : Charge (obs W) :=
  ⟨norm_obs W,obs_add W⟩

def cut (A : NoiseSet) {S : Set (ℝ × ℝ)} (h : MeasurableSet S) : NoiseSet where
  carrier := A.carrier ∩ S
  measurable := A.measurable.inter h
  nonnegTime := fun p hp => A.nonnegTime p hp.1
  finiteVolume := ne_top_of_le_ne_top A.finiteVolume (measure_mono inter_subset_left)

def rest (A B : NoiseSet) := cut A B.measurable.compl

omit [IsProbabilityMeasure P] in
theorem Charge.exhaust {X : NoiseSet → Lp ℝ 2 P} (hx : Charge X)
    {U : ℕ → NoiseSet} {A : NoiseSet} (hm : Monotone fun n => (U n).carrier)
    (hs : ∀ n, (U n).carrier ⊆ A.carrier)
    (he : ∀ᵐ z ∂volume, z ∈ A.carrier → ∃ n, z ∈ (U n).carrier) :
    Tendsto (fun n => X (U n)) atTop (𝓝 (X A)) := by
  let S (n : ℕ) := A.carrier \ (U n).carrier
  have ht := tendsto_measure_iInter_atTop (μ := volume) (s := S)
    (fun n => (A.measurable.diff (U n).measurable).nullMeasurableSet)
    (fun i j hij => sdiff_subset_sdiff_right (hm hij))
    ⟨0,ne_top_of_le_ne_top A.finiteVolume (measure_mono sdiff_subset)⟩
  have hz : volume (⋂ n, S n) = 0 := by
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [he] with z h hh
    obtain ⟨n,hn⟩ := h (mem_iInter.mp hh 0).1
    exact (mem_iInter.mp hh n).2 hn
  rw [hz] at ht
  have hl := (ENNReal.tendsto_toReal (by simp : (0 : ℝ≥0∞) ≠ ∞) |>.comp ht).sqrt
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Function.comp_def,ENNReal.toReal_zero,Real.sqrt_zero] at hl
  apply hl.congr'
  refine Eventually.of_forall fun n => ?_
  have hh : X A = X (U n) + X (rest A (U n)) :=
    hx.2 _ _ _ disjoint_sdiff_right (by
      change A.carrier = (U n).carrier ∪ (A.carrier \ (U n).carrier)
      exact (union_sdiff_cancel (hs n)).symm)
  change Real.sqrt (volume.real (rest A (U n)).carrier) = dist (X (U n)) (X A)
  rw [dist_comm,dist_eq_norm,hh,add_sub_cancel_left]
  rw [← hx.1,Real.sqrt_sq (norm_nonneg _)]

def Good (S : Set (ℝ × ℝ)) := ∃ A : NoiseSet, A.carrier = S ∧ obs W A = raw W A

variable {W} {S T : Set (ℝ × ℝ)}

theorem Good.union (h : Good W S) (g : Good W T) (hd : Disjoint S T) :
    Good W (S ∪ T) := by
  obtain ⟨A,rfl,ha⟩ := h
  obtain ⟨B,rfl,hb⟩ := g
  let C : NoiseSet := ⟨_,A.measurable.union B.measurable,
    fun p hp => hp.elim (A.nonnegTime p) (B.nonnegTime p),by
      exact (measure_union_lt_top A.finiteVolume.lt_top B.finiteVolume.lt_top).ne⟩
  refine ⟨C,rfl,?_⟩
  rw [obs_add W A B C hd rfl,(raw_charge W).2 A B C hd rfl,ha,hb]

theorem Good.diff (h : Good W S) (g : Good W T) (ht : T ⊆ S) :
    Good W (S \ T) := by
  obtain ⟨A,rfl,ha⟩ := h
  obtain ⟨B,rfl,hb⟩ := g
  let C := rest A B
  have hu : A.carrier = B.carrier ∪ C.carrier := (union_sdiff_cancel ht).symm
  have hd : Disjoint B.carrier C.carrier := disjoint_sdiff_right
  rw [obs_add W B C A hd hu,(raw_charge W).2 B C A hd hu,hb] at ha
  exact ⟨C,rfl,add_left_cancel ha⟩

theorem Good.increasing {f : ℕ → Set (ℝ × ℝ)} (hm : Monotone f)
    (h : ∀ n, Good W (f n)) (hf : volume (⋃ n, f n) ≠ ∞) :
    Good W (⋃ n, f n) := by
  choose U hu he using h
  let A : NoiseSet := ⟨⋃ n, f n,.iUnion (fun n => hu n ▸ (U n).measurable),by
    intro z hz
    obtain ⟨n,hn⟩ := mem_iUnion.mp hz
    exact (U n).nonnegTime z (by rw [hu]; exact hn),hf⟩
  have hmono : Monotone (fun n => (U n).carrier) := by simp only [hu]; exact hm
  have hs (n) : (U n).carrier ⊆ A.carrier := by rw [hu]; exact subset_iUnion f n
  have hx : ∀ᵐ z ∂volume, z ∈ A.carrier → ∃ n, z ∈ (U n).carrier := by
    exact ae_of_all _ fun z hz => by simp only [hu]; exact mem_iUnion.mp hz
  exact ⟨A,rfl,tendsto_nhds_unique
    (((obs_charge W).exhaust hmono hs hx).congr (fun n => he n))
    ((raw_charge W).exhaust hmono hs hx)⟩

end Noise
end Theory05.Walsh
