import Unified.CoupleWalsh
import Unified.CoupleAugment

/-! Bounded rational rectangles suffice for the white-noise monotone class.
Cutting a rational lower orthant by (0,n] × (-n,n] again gives one such
rectangle. The omitted time-zero slice has zero product volume. -/

open MeasureTheory Set MeasurableSpace SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

abbrev WhiteIndex := ℚ × ℚ × ℚ × ℚ

/-- Both rational time endpoints are clipped from below at zero. -/
def whiteRect (i : WhiteIndex) : NoiseSet :=
  let D : SpatialCell := ⟨Ioc (i.2.2.1:ℝ) (i.2.2.2:ℝ),measurableSet_Ioc,measure_Ioc_lt_top.ne⟩
  D.rectangle (i.1:ℝ).toNNReal (i.2.1:ℝ).toNNReal

namespace WhiteCode
private def box (n : ℕ) := whiteRect (0,n,-(n:ℚ),n)

private lemma box_carrier (n : ℕ) : (box n).carrier =
    Ioc (0:ℝ) n ×ˢ Ioc (-(n:ℝ)) n := by
  simp [box,whiteRect,SpatialCell.rectangle]

private def cutNoise (B : NoiseSet) (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) : NoiseSet where
  carrier := B.carrier ∩ s
  measurable := B.measurable.inter hs
  nonnegTime := fun p hp => B.nonnegTime p hp.1
  finiteVolume := ne_top_of_le_ne_top B.finiteVolume (measure_mono inter_subset_left)

private theorem noise_eq {A B : NoiseSet} (h : A.carrier = B.carrier) : A = B := by
  cases A
  cases B
  congr


private def rays : Set (Set ℝ) := ⋃ a : ℚ, {Iic (a:ℝ)}

private theorem noise_gen :
    (inferInstance : MeasurableSpace (ℝ × ℝ)) = generateFrom (image2 (· ×ˢ ·) rays rays) := by
  have h : IsCountablySpanning rays := by
    refine ⟨fun n : ℕ => Iic (n:ℝ),fun n => ?_,eq_univ_of_forall fun x => ?_⟩
    · exact mem_iUnion.mpr ⟨(n:ℚ),by simp⟩
    obtain ⟨n,hn⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨n,hn.le⟩
  have he : generateFrom rays = (inferInstance : MeasurableSpace ℝ) :=
    (BorelSpace.measurable_eq.trans Real.borel_eq_generateFrom_Iic_rat).symm
  exact (generateFrom_eq_prod he he h h).symm

variable (p : NoiseSet → Prop)
    (h0 : ∀ A : NoiseSet, volume A.carrier = 0 → p A)
    (hr : ∀ i : WhiteIndex, p (whiteRect i))
    (hu : ∀ A B C : NoiseSet, Disjoint A.carrier B.carrier →
      A.carrier ∪ B.carrier = C.carrier → p A → p B → p C)
    (hd : ∀ A B C : NoiseSet, Disjoint A.carrier B.carrier →
      A.carrier ∪ B.carrier = C.carrier → p A → p C → p B)
    (hl : ∀ (A : ℕ → NoiseSet) (B : NoiseSet), Monotone (fun n => (A n).carrier) →
      (⋃ n, (A n).carrier) = B.carrier → (∀ n, p (A n)) → p B)

include h0 hr hu hd hl

private theorem cut_induction (n : ℕ)
    (s : Set (ℝ × ℝ)) (hs : MeasurableSet s) : p (cutNoise (box n) s hs) := by
  let B := box n
  induction s,hs using MeasurableSpace.induction_on_inter noise_gen
      (Real.isPiSystem_Iic_rat.prod Real.isPiSystem_Iic_rat) with
  | empty => apply h0; simp [cutNoise]
  | basic S hS =>
    obtain ⟨_,h₁,_,h₂,rfl⟩ := hS
    obtain ⟨r,he₁⟩ := mem_iUnion.mp h₁
    obtain ⟨q,hq⟩ := mem_iUnion.mp h₂
    obtain rfl := mem_singleton_iff.mp he₁
    obtain rfl := mem_singleton_iff.mp hq
    have he (h) : cutNoise (box n) (Iic (r:ℝ) ×ˢ Iic (q:ℝ)) h =
        whiteRect (0,min (n:ℚ) r,-(n:ℚ),min (n:ℚ) q) := by
      apply noise_eq
      ext x
      simp only [cutNoise,box_carrier,whiteRect,SpatialCell.rectangle,mem_inter_iff,mem_prod,
        mem_Ioc,mem_Iic,Rat.cast_zero,Rat.cast_natCast,Rat.cast_min,Rat.cast_neg,
        Real.coe_toNNReal',le_min_iff]
      grind
    rw [he]
    exact hr _
  | compl S hS ih =>
    apply hd (cutNoise B S hS) _ B _ _ ih (hr (0,n,-(n:ℚ),n))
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
theorem induction (A : NoiseSet) : p A := by
  let B (n : ℕ) := cutNoise (box n) A.carrier A.measurable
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
  · refine hl B R ?_ ?_ (fun n => cut_induction p h0 hr hu hd hl n A.carrier A.measurable)
    · intro n k hnk x hx
      simp only [B,cutNoise,box_carrier,mem_inter_iff,mem_prod,mem_Ioc] at hx ⊢
      have h : (n:ℝ) ≤ k := Nat.cast_le.mpr hnk
      exact ⟨⟨⟨hx.1.1.1,hx.1.1.2.trans h⟩,⟨(neg_le_neg h).trans_lt hx.1.2.1,hx.1.2.2.trans h⟩⟩,hx.2⟩
    · ext x
      simp only [B,R,cutNoise,box_carrier,mem_inter_iff,mem_prod,mem_Ioc,
        mem_iUnion,mem_ofPred_eq]
      constructor
      · exact fun ⟨_,hx⟩ => ⟨hx.2,hx.1.1.1⟩
      · rintro ⟨ha,hp⟩
        obtain ⟨n,hn⟩ := exists_nat_gt (max x.1 |x.2|)
        obtain ⟨ht,hy⟩ := max_lt_iff.mp hn
        exact ⟨n,⟨⟨hp,ht.le⟩,(abs_lt.mp hy).1,(abs_lt.mp hy).2.le⟩,ha⟩

end WhiteCode
end Unified.Couple
