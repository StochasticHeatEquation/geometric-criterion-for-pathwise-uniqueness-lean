import DS5R16Mecke

/-! The intensity comparison is used only for the mark variable. The
    first-point law then transfers the full record without a normalizing
    factor and without discarding the outside configuration. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


variable {φ : Point → Point} {L : Set Point}

def movePoint (φ : Point → Point) (z : Point × Input) := (φ z.1,z.2)

theorem move_meas (mf : Measurable φ) : Measurable (movePoint φ) :=
  (mf.comp measurable_fst).prodMk measurable_snd

theorem move_le (mf : Measurable φ) (time : ∀ p, (φ p).1 = p.1)
    (ml : MeasurableSet L) (rate : ((stream W).restrict L).map φ ≤ stream W) :
    ((incoming W).restrict (L ×ˢ univ)).map (movePoint φ) ≤ incoming W := by
  letI : IsFiniteMeasure (stream W) := isFiniteMeasure_restrict.mpr W.finite
  have eq : movePoint φ ⁻¹' free W = free W := by
    ext z
    simp only [free,mem_preimage,mem_ofPred_eq,movePoint,time]
  have price : (((stream W).restrict L).prod (law a)).map (movePoint φ) ≤
      (stream W).prod (law a) := by
    change (((stream W).restrict L).prod (law a)).map (Prod.map φ id) ≤ _
    rw [← Measure.map_prod_map _ _ mf measurable_id,Measure.map_id]
    exact Measure.prod_mono rate le_rfl
  have e : ((incoming W).restrict (L ×ˢ univ)).map (movePoint φ) =
      ((((stream W).restrict L).prod (law a)).map (movePoint φ)).restrict (free W) := by
    rw [Measure.restrict_map (move_meas mf) (free_meas W),eq,
      Measure.restrict_prod_eq_prod_univ,incoming,
      Measure.restrict_restrict (ml.prod MeasurableSet.univ),
      Measure.restrict_restrict (free_meas W),inter_comm]
  rw [e]
  exact Measure.restrict_mono (subset_refl _) price

theorem raw_test (mf : Measurable φ) (time : ∀ p, (φ p).1 = p.1)
    (ml : MeasurableSet L) (rate : ((stream W).restrict L).map φ ≤ stream W)
    {A B : Set Input} (ma : MeasurableSet A) (mb : MeasurableSet B)
    (application : ∀ᵐ ν ∂law a, ν ∈ A → let p := selector ν W.carrier
      ν W.carrier ≠ 0 ∧ p ∈ L ∧ replace ν p (φ p) ∈ B) :
    law a A ≤ law a B := by
  have inside : A ≤ᵐ[law a] A ∩ events W := by
    filter_upwards [application] with ν hn h using ⟨h,(hn h).1⟩
  have low : addPoint ⁻¹' A ≤ᵐ[incoming W]
      (movePoint φ ⁻¹' (addPoint ⁻¹' B)) ∩ (L ×ˢ univ) := by
    filter_upwards [actual_first W,record_ae W application] with z h hs ha
    obtain ⟨_,mark,edit⟩ := hs ha
    rw [h.1] at mark edit
    rw [h.2] at edit
    exact ⟨edit,mark,mem_univ _⟩
  have price := move_le mf time ml rate
  calc
    law a A ≤ law a (A ∩ events W) := measure_mono_ae inside
    _ = incoming W (addPoint ⁻¹' A) := by
      rw [← Measure.restrict_apply ma,← insertion,Measure.map_apply addPoint_meas ma]
    _ ≤ incoming W ((movePoint φ ⁻¹' (addPoint ⁻¹' B)) ∩ (L ×ˢ univ)) := measure_mono_ae low
    _ = ((incoming W).restrict (L ×ˢ univ)).map (movePoint φ) (addPoint ⁻¹' B) := by
      rw [Measure.map_apply (move_meas mf) (addPoint_meas mb),
          Measure.restrict_apply (move_meas mf (addPoint_meas mb))]
    _ ≤ incoming W (addPoint ⁻¹' B) := price _
    _ = law a (B ∩ events W) := by
      rw [← Measure.restrict_apply mb,← insertion,Measure.map_apply addPoint_meas mb]
    _ ≤ law a B := measure_mono inter_subset_left

open DS5.Trace

theorem raw_cut {S C : Set Input} {T : S → S} {w : Input → ℝ}
    (full : ∀ᵐ x ∂law a, x ∈ S) (mt : Measurable T)
    (edit : Edit W (extend T) C w) (mc : NullMeasurableSet C (law a))
    (mf : Measurable φ) (time : ∀ p, (φ p).1 = p.1)
    (ml : MeasurableSet L) (rate : ((stream W).restrict L).map φ ≤ stream W)
    (rule : ∀ᵐ ν ∂law a, ν ∈ C → let p := selector ν W.carrier
      p ∈ L ∧ φ p = (p.1,p.2.1,w ν)) :
    RawCut a T C 1 := by
  intro B mb
  rw [ENNReal.coe_one,one_mul]
  obtain ⟨D,md,hD⟩ := DS5.Trace.preimage full
    (m₁:=inferInstance) (m₂:=inferInstance) mt mb
  obtain ⟨E,me,hE⟩ := mc
  have swap : extend T ⁻¹' B ∩ C =ᵐ[law a] D ∩ E := by
    filter_upwards [hD,hE] with ν hd he
    exact and_congr hd he
  rw [measure_congr swap]
  apply raw_test mf time ml rate (md.inter me) mb
  filter_upwards [swap,edit,rule] with ν hs he hr h
  obtain ⟨hb,hc⟩ := hs.mpr h
  obtain ⟨nonempty,_,_,act⟩ := he.2 hc
  refine ⟨nonempty,(hr hc).1,?_⟩
  change extend T ν ∈ B at hb
  rw [(hr hc).2,← act]
  exact hb

#print axioms move_le
#print axioms raw_test
#print axioms raw_cut
end DS5.Push
