import DS5R17Move
import CMImageArray

noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight
open DotCM DotCM.Canon DotCM.Mix
namespace DS5.WhitePush
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {E : Type*} [n : MeasurableSpace E] (W : WhiteNoise P F)
    (ν : Measure E) [IsProbabilityMeasure ν]

open Unified Unified.Local16
open Group17.StableArray (Sheet startQ stopQ)
open G23.JointLaw (WhiteData)

def fixed (φ : PlaneL) : MeasurableSpace (Sample W ν) where
  MeasurableSet' S := ∀ z, T W ν φ z ∈ S ↔ z ∈ S
  measurableSet_empty := fun z => Iff.rfl
  measurableSet_compl := fun S h z => not_congr (h z)
  measurableSet_iUnion := by
    intro S h z
    rw [Set.mem_iUnion, Set.mem_iUnion]
    exact exists_congr (fun i => h i z)

theorem value (B A : NoiseSet) (z : Sample W ν) :
    noise W ν A (T W ν (unitCell B) z) =
      noise W ν A z + volume.real (A.carrier ∩ B.carrier) / Real.sqrt (volume.real B.carrier) := by
  change translate (unitCell B) (input W ν z).1 A = _
  rw [translate,cell_overlap]
  rfl

theorem raw_fixed {u : ℝ≥0} {B : NoiseSet} (later : ∀ p ∈ B.carrier, (u:ℝ) < p.1) :
    raw W ν u ≤ fixed W ν (unitCell B) := by
  change (MeasurableSpace.comap (start W ν) n ⊔
    ⨆ A : Past u, MeasurableSpace.comap (noise W ν A.val) inferInstance) ≤ _
  apply sup_le
  · apply measurable_iff_comap_le.mp
    intro S ms z
    exact Iff.rfl
  apply iSup_le
  intro A
  apply measurable_iff_comap_le.mp
  intro S ms z
  have hx : A.val.carrier ∩ B.carrier = ∅ :=
    eq_empty_of_forall_notMem fun p hp => (later p hp.2).not_ge (A.property p hp.1)
  change noise W ν A.val (T W ν (unitCell B) z) ∈ S ↔ noise W ν A.val z ∈ S
  rw [value,hx,measureReal_empty,zero_div,add_zero]

theorem history_fixed {s u : ℝ≥0} (lt : s < u) {B : NoiseSet}
    (later : ∀ p ∈ B.carrier, (u:ℝ) < p.1) {S : Set (Sample W ν)}
    (ms : MeasurableSet[history W ν s] S) :
    T W ν (unitCell B) ⁻¹' S =ᵐ[law W ν] S := by
  unfold Canon.history usual at ms
  rw [Filtration.rightCont_eq] at ms
  have h : MeasurableSet[aug (law W ν) (raw W ν u)] S :=
    MeasurableSpace.measurableSet_iInf.mp (MeasurableSpace.measurableSet_iInf.mp ms u) lt
  obtain ⟨A,ma,eq⟩ := h
  have fix : T W ν (unitCell B) ⁻¹' A = A := Set.ext (raw_fixed W ν later _ ma)
  exact ((qmp_T W ν (unitCell B)).preimage_ae_eq eq).trans
    (by rw [fix]; exact eq.symm)

theorem weight_fixed {s u : ℝ≥0} (lt : s < u) {B : NoiseSet}
    (later : ∀ p ∈ B.carrier, (u:ℝ) < p.1) {w : Sample W ν → ℝ}
    (mw : Measurable[history W ν s] w) :
    ∀ᵐ z ∂law W ν, w (T W ν (unitCell B) z) = w z := by
  have ev (q : ℚ) : ∀ᵐ z ∂law W ν, w (T W ν (unitCell B) z) < q ↔ w z < q := by
    filter_upwards [history_fixed W ν lt later (mw (show MeasurableSet (Iio (q:ℝ)) from measurableSet_Iio))] with z hz
    exact hz
  filter_upwards [ae_all_iff.mpr ev] with z hz
  rcases lt_trichotomy (w (T W ν (unitCell B) z)) (w z) with h|h|h
  · obtain ⟨q,a,b⟩ := exists_rat_btwn h
    exact (b.not_ge ((hz q).mp a).le).elim
  · exact h
  · obtain ⟨q,a,b⟩ := exists_rat_btwn h
    exact (b.not_ge ((hz q).mpr a).le).elim

variable [F.IsComplete P] [F.IsRightContinuous]

theorem future_fixed {t : ℝ≥0} {B : NoiseSet}
    (before : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ)) (z : Sample W ν) :
    Strong.futureWhite (driver W ν) t (T W ν (unitCell B) z) =
      Strong.futureWhite (driver W ν) t z := by
  funext i
  let A := (G23.JointLaw.cell i).rectangle (t + startQ i.val) (t + stopQ i.val)
  have hx : A.carrier ∩ B.carrier = ∅ := by
    refine eq_empty_of_forall_notMem fun p hp => ?_
    have ht : (t:ℝ) ≤ ((t + startQ i.val:ℝ≥0):ℝ) := by simp
    exact (ht.trans_lt hp.1.1.1).not_ge (before p hp.2)
  change Real.sqrt 2 * noise W ν A (T W ν (unitCell B) z) = Real.sqrt 2 * noise W ν A z
  rw [value,hx,measureReal_empty,zero_div,add_zero]

end DS5.WhitePush
