import Unified.Theory05.NoiseCharge

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}
namespace Noise
variable [IsProbabilityMeasure P]

open MeasurableSpace

variable (W : WhiteNoise P F)

theorem good_rect (D : SpatialCell) (t : ℝ≥0) : Good W (Ioc 0 (t : ℝ) ×ˢ D.carrier) :=
  ⟨D.rectangle 0 t,by simp [SpatialCell.rectangle],obs_rectangle W D bot_le⟩

theorem good_empty : Good W ∅ := by
  let D : SpatialCell := ⟨∅,.empty,by simp⟩
  simpa [D] using good_rect W D 0

theorem good_disjoint {f : ℕ → Set (ℝ × ℝ)}
    (hd : Pairwise (fun i j => Disjoint (f i) (f j))) (hf : ∀ i, Good W (f i))
    (hfin : volume (⋃ i, f i) ≠ ∞) : Good W (⋃ i, f i) := by
  let g (n : ℕ) := ⋃ i < n, f i
  have hg (n : ℕ) : Good W (g n) := by
    induction n with
    | zero => simpa [g] using good_empty W
    | succ n ih =>
      have he : g (n+1) = g n ∪ f n := by ext x; simp [g]; grind
      rw [he]
      exact ih.union (hf n) (Set.disjoint_iUnion_left.mpr fun i =>
        Set.disjoint_iUnion_left.mpr fun hi => hd hi.ne)
  have hm : Monotone g := fun i j hij x hx => by
    obtain ⟨k,hk,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨k,lt_of_lt_of_le hk hij,hx⟩
  have he : (⋃ n, g n) = ⋃ n, f n := by
    ext x
    simp only [g,mem_iUnion,exists_prop]
    exact ⟨fun ⟨_,i,_,hi⟩ => ⟨i,hi⟩,fun ⟨i,hi⟩ => ⟨i+1,i,Nat.lt_succ_self i,hi⟩⟩
  rw [← he] at hfin ⊢
  exact Good.increasing hm hg hfin

def cell (n : ℕ) : SpatialCell := ⟨Icc (-(n:ℝ)) n,measurableSet_Icc,measure_Icc_lt_top.ne⟩
def box (n : ℕ) := (cell n).rectangle 0 n

theorem good_box (n : ℕ) {S : Set (ℝ × ℝ)} (hs : MeasurableSet S) :
    Good W ((box n).carrier ∩ S) := by
  let G : Set (Set ℝ) := range Iic
  have hgen : generateFrom G = (inferInstance : MeasurableSpace ℝ) :=
    (borel_eq_generateFrom_Iic ℝ).symm.trans (BorelSpace.measurable_eq (α := ℝ)).symm
  have hspan : IsCountablySpanning G := by
    refine ⟨fun k => Iic (k:ℝ),fun k => ⟨_,rfl⟩,eq_univ_of_forall fun x => ?_⟩
    obtain ⟨k,hk⟩ := exists_nat_gt x
    exact mem_iUnion.mpr ⟨k,hk.le⟩
  have hpi : IsPiSystem G := isPiSystem_Iic
  have hb : Good W (box n).carrier := by
    simpa [box,SpatialCell.rectangle] using good_rect W (cell n) n
  induction S, hs using MeasurableSpace.induction_on_inter
      (generateFrom_eq_prod hgen hgen hspan hspan).symm (hpi.prod hpi) with
  | empty => simpa using good_empty W
  | basic T ht =>
    obtain ⟨_,⟨r,rfl⟩,_,⟨x,rfl⟩,rfl⟩ := ht
    let D : SpatialCell := ⟨_,(cell n).measurable.inter (show MeasurableSet (Iic x) from measurableSet_Iic),
      measure_ne_top_of_subset inter_subset_left (cell n).finiteVolume⟩
    have he : (box n).carrier ∩ (Iic r ×ˢ Iic x) =
        Ioc 0 ((min (n:ℝ≥0) r.toNNReal : ℝ≥0) : ℝ) ×ˢ D.carrier := by
      ext z
      simp only [box,SpatialCell.rectangle,mem_inter_iff,mem_prod,mem_Ioc,mem_Iic,
        NNReal.coe_zero,NNReal.coe_natCast,NNReal.coe_min,le_min_iff,Real.coe_toNNReal',D]
      rcases le_total 0 r with h|h
      · rw [max_eq_left h]; tauto
      · rw [max_eq_right h]; grind
    rw [he]
    exact good_rect W D _
  | compl t _ ih =>
    rw [show (box n).carrier ∩ tᶜ = (box n).carrier \ ((box n).carrier ∩ t) by ext; simp]
    exact hb.diff ih inter_subset_left
  | iUnion f hd _ ih =>
    rw [inter_iUnion]
    exact good_disjoint W (fun _ _ hij => (hd hij).mono inter_subset_right inter_subset_right)
      ih (measure_ne_top_of_subset (iUnion_subset fun _ => inter_subset_left) (box n).finiteVolume)

theorem positive_time : ∀ᵐ z : ℝ × ℝ ∂volume, z.1 ≠ 0 := by
  rw [Measure.volume_eq_prod]
  exact Measure.quasiMeasurePreserving_fst.ae (show ∀ᵐ x : ℝ ∂volume, x ≠ 0 by simp [ae_iff])

theorem identify (A : NoiseSet) : obs W A = raw W A := by
  choose U hu he using fun n => good_box W n A.measurable
  have hm : Monotone fun n => (U n).carrier := by
    intro i j hij
    simp only [hu]
    refine inter_subset_inter ?_ subset_rfl
    intro z hz
    simp [box,cell,SpatialCell.rectangle] at hz ⊢
    have h : (i:ℝ) ≤ j := by exact_mod_cast hij
    grind
  have hs (n) : (U n).carrier ⊆ A.carrier := by rw [hu]; exact inter_subset_right
  have hx : ∀ᵐ z ∂volume, z ∈ A.carrier → ∃ n, z ∈ (U n).carrier := by
    filter_upwards [positive_time] with z hz ha
    obtain ⟨n,hn⟩ := exists_nat_gt (max z.1 |z.2|)
    refine ⟨n,?_⟩
    rw [hu]
    refine ⟨?_,ha⟩
    have ht := lt_of_le_of_ne (A.nonnegTime z ha) (Ne.symm hz)
    simp [box,cell,SpatialCell.rectangle]
    exact ⟨⟨ht,(le_max_left ..).trans hn.le⟩,abs_le.mp ((le_max_right ..).trans hn.le)⟩
  exact tendsto_nhds_unique (((obs_charge W).exhaust hm hs hx).congr he)
    ((raw_charge W).exhaust hm hs hx)

#print axioms identify
end Noise
end Theory05.Walsh
