import SheTheorem.ElementaryIntegral

open MeasureTheory Set MeasurableSpace SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift

private def cutNoise (B : NoiseSet) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) : NoiseSet where
  carrier := B.carrier ∩ s
  measurable := B.measurable.inter hs
  nonnegTime := fun p hp => B.nonnegTime p hp.1
  finiteVolume := ne_top_of_le_ne_top B.finiteVolume (measure_mono inter_subset_left)

private theorem noise_eq {A B : NoiseSet} (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  congr


private theorem noise_gen :
    (inferInstance : MeasurableSpace (ℝ × ℝ)) =
      generateFrom (image2 (· ×ˢ ·) (range (Iic : ℝ → Set ℝ)) {s : Set ℝ | MeasurableSet s}) := by
  have h : IsCountablySpanning (range (Iic : ℝ → Set ℝ)) := by
    refine ⟨fun n : ℕ => Iic (n:ℝ),fun n => mem_range_self _,eq_univ_of_forall fun x => ?_⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  exact (generateFrom_eq_prod (BorelSpace.measurable_eq.trans (borel_eq_generateFrom_Iic ℝ)).symm
    generateFrom_measurableSet h isCountablySpanning_measurableSet).symm

variable (p : NoiseSet → Prop)
    (h0 : ∀ A : NoiseSet, volume A.carrier = 0 → p A)
    (hr : ∀ (D : SpatialCell) (s t : ℝ≥0), s ≤ t → p (D.rectangle s t))
    (hu : ∀ A B C : NoiseSet, Disjoint A.carrier B.carrier →
      A.carrier ∪ B.carrier = C.carrier → p A → p B → p C)
    (hd : ∀ A B C : NoiseSet, Disjoint A.carrier B.carrier →
      A.carrier ∪ B.carrier = C.carrier → p A → p C → p B)
    (hl : ∀ (A : ℕ → NoiseSet) (B : NoiseSet), Monotone (fun n => (A n).carrier) →
      (⋃ n, (A n).carrier) = B.carrier → (∀ n, p (A n)) → p B)

include h0 hr hu hd hl

private theorem cut_induction (D : SpatialCell) (T : ℝ≥0)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) : p (cutNoise (D.rectangle 0 T) s hs) := by
  let B := D.rectangle 0 T
  induction s,hs using MeasurableSpace.induction_on_inter noise_gen
      (isPiSystem_Iic.prod isPiSystem_measurableSet) with
  | empty => apply h0; simp [cutNoise]
  | basic S hS =>
    obtain ⟨_,⟨r,rfl⟩,U,hU,rfl⟩ := hS
    let E : SpatialCell := ⟨D.carrier ∩ U,D.measurable.inter hU,
      ne_top_of_le_ne_top D.finiteVolume (measure_mono inter_subset_left)⟩
    have he (h) : cutNoise (D.rectangle 0 T) (Iic r ×ˢ U) h =
        E.rectangle 0 (min T r.toNNReal) := by
      apply noise_eq
      ext x
      simp only [E,cutNoise,SpatialCell.rectangle,mem_inter_iff,mem_prod,mem_Ioc,mem_Iic,
        NNReal.coe_zero,NNReal.coe_min,Real.coe_toNNReal',le_min_iff]
      grind
    rw [he]
    exact hr _ _ _ bot_le
  | compl S hS ih =>
    apply hd (cutNoise B S hS) _ B _ _ ih (hr D 0 T bot_le)
    · exact disjoint_compl_right.mono inter_subset_right inter_subset_right
    · simp only [cutNoise, B,← inter_union_distrib_left,union_compl_self,inter_univ]
  | iUnion f hf hm ih =>
    let U (n : ℕ) := ⋃ i < n, f i
    have hU n : MeasurableSet (U n) := MeasurableSet.iUnion fun i =>
      MeasurableSet.iUnion fun _ => hm i
    let A n := cutNoise B (U n) (hU n)
    refine hl A _ ?_ ?_ ?_
    · intro n k hnk
      apply inter_subset_inter_right
      intro x hx
      simp only [U,mem_iUnion] at hx ⊢
      obtain ⟨i,hi,hx⟩ := hx
      exact ⟨i,hi.trans_le hnk,hx⟩
    · change (⋃ n, B.carrier ∩ U n) = B.carrier ∩ ⋃ i, f i
      rw [← inter_iUnion]
      congr 1
      ext x
      simp only [U,mem_iUnion]
      exact ⟨fun ⟨n,i,_,h⟩ => ⟨i,h⟩,fun ⟨i,h⟩ => ⟨i+1,i,lt_add_one _,h⟩⟩
    · intro n
      induction n with
      | zero => apply h0; simp [A,cutNoise,U]
      | succ n hn =>
        refine hu (A n) (cutNoise B (f n) (hm n)) _ ?_ ?_ hn (ih n)
        · have hdis : Disjoint (U n) (f n) :=
            disjoint_iUnion_left.mpr fun i => disjoint_iUnion_left.mpr fun h => hf (ne_of_lt h)
          exact hdis.mono inter_subset_right inter_subset_right
        · simp only [A,cutNoise,U,biUnion_lt_succ,inter_union_distrib_left]

/-- Extend a property of white-noise rectangles to all finite-volume Borel noise sets.
The positive-time exhaustion excludes time zero, whose contribution is handled by nullity. -/
theorem noise_induction (A : NoiseSet) : p A := by
  let D (n : ℕ) : SpatialCell :=
    ⟨Icc (-(n:ℝ)) n,measurableSet_Icc,measure_Icc_lt_top.ne⟩
  let B (n : ℕ) := cutNoise ((D n).rectangle 0 n) A.carrier A.measurable
  let Z := cutNoise A {x | x.1 = 0} (measurableSet_eq_fun measurable_fst measurable_const)
  let R := cutNoise A {x | 0 < x.1} (measurableSet_lt measurable_const measurable_fst)
  apply hu Z R A
  · exact disjoint_left.mpr fun x hx hy => (show 0 < x.1 from hy.2).ne'
      (show x.1 = 0 from hx.2)
  · ext x
    simp only [Z,R,cutNoise,mem_union,mem_inter_iff,mem_ofPred_eq]
    have := A.nonnegTime x
    grind
  · apply h0
    have hz : ∀ᵐ x : ℝ × ℝ ∂volume, x.1 ≠ 0 := by
      rw [Measure.volume_eq_prod]
      exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff])
    apply measure_mono_null (t := {x : ℝ × ℝ | ¬ (x.1 ≠ 0)}) _ (ae_iff.mp hz)
    exact fun _ hx => not_not.mpr hx.2
  · refine hl B R ?_ ?_ (fun n => cut_induction p h0 hr hu hd hl (D n) n A.carrier A.measurable)
    · intro n k hnk x hx
      simp only [B,cutNoise,SpatialCell.rectangle,D,mem_inter_iff,mem_prod,mem_Ioc,mem_Icc,
        NNReal.coe_zero,NNReal.coe_natCast] at hx ⊢
      have h : (n:ℝ) ≤ k := Nat.cast_le.mpr hnk
      exact ⟨⟨⟨hx.1.1.1,hx.1.1.2.trans h⟩,⟨(neg_le_neg h).trans hx.1.2.1,hx.1.2.2.trans h⟩⟩,hx.2⟩
    · ext x
      simp only [B,R,cutNoise,SpatialCell.rectangle,D,mem_inter_iff,mem_prod,mem_Ioc,mem_Icc,
        NNReal.coe_zero,NNReal.coe_natCast,mem_iUnion,mem_ofPred_eq]
      constructor
      · exact fun ⟨_,hx⟩ => ⟨hx.2,hx.1.1.1⟩
      · rintro ⟨ha,hp⟩
        obtain ⟨n,hn⟩ := exists_nat_gt (max x.1 |x.2|)
        obtain ⟨ht,hy⟩ := max_le_iff.mp hn.le
        exact ⟨n,⟨⟨hp,ht⟩,abs_le.mp hy⟩,ha⟩

end Unified.Shift
