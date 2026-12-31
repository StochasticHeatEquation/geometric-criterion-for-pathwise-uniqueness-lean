import SHEUnified.CountableRecord
import Unified.Theory14.SitePRM

open MeasureTheory ProbabilityTheory Set Unified.Theory14
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified
variable {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {v : ℝ} {A : Ω → Set (ℝ × M)}

/-- Decode a point in the first window whose mark domain contains it.
Even on inconsistent records the decoded pieces are disjoint. -/
def recordSlice (η : Measure M) [SigmaFinite η] (n : ℕ) : Set (ℝ × M) :=
  univ ×ˢ disjointed (spanningSets η) n

def recordPoints (η : Measure M) [SigmaFinite η] (z : ChainCode) : Set (ℝ × M) :=
  ⋃ n, recordSlice η n ∩ windowPoints M (z n)

def recordMass (η : Measure M) [SigmaFinite η] (B : Set (ℝ × M)) (z : ChainCode) : ℝ≥0∞ :=
  ∑' n, (windowCount (B ∩ recordSlice η n) (z n) : ℝ≥0∞)

theorem recordMass_measurable (η : Measure M) [SigmaFinite η]
    {B : Set (ℝ × M)} (mb : MeasurableSet B) : Measurable (recordMass η B) := by
  unfold recordMass
  apply Measurable.tsum
  intro n
  have ms : MeasurableSet (recordSlice η n) :=
    MeasurableSet.univ.prod (MeasurableSet.disjointed (measurableSet_spanningSets η) n)
  exact (Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp
    ((windowCount_measurable (mb.inter ms)).comp (measurable_pi_apply n))

theorem recordMass_exact (η : Measure M) [SigmaFinite η] (B : Set (ℝ × M)) (z : ChainCode) :
    Measure.count (B ∩ recordPoints η z) = recordMass η B z := by
  let E (n : ℕ) := B ∩ (recordSlice η n ∩ windowPoints M (z n))
  have disj : Pairwise (fun i j => Disjoint (E i) (E j)) := by
    intro i j hij
    apply disjoint_left.mpr
    intro p hp hq
    exact disjoint_left.mp (disjoint_disjointed (spanningSets η) hij) hp.2.1.2 hq.2.1.2
  have meas (n) : MeasurableSet (E n) := by
    have fin : (windowPoints M (z n)).Finite := (readWindow M (z n)).finite_toSet
    exact (fin.subset (fun _ hp => hp.2.2 : E n ⊆ windowPoints M (z n))).measurableSet
  rw [recordPoints,inter_iUnion,measure_iUnion disj meas,recordMass]
  refine tsum_congr fun n => ?_
  rw [show E n = (B ∩ recordSlice η n) ∩ windowPoints M (z n) from
    (inter_assoc B _ _).symm,windowCount_exact]

theorem recordPoints_exact (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A) :
    ∀ᵐ ω ∂P, recordPoints η (chainRecord I ω) = A ω := by
  filter_upwards [(chainRecord_exact I).2] with ω h
  ext p
  constructor
  · intro hp
    obtain ⟨n,_,hn⟩ := mem_iUnion.mp hp
    rw [h n] at hn
    exact hn.2
  · intro hp
    obtain ⟨n,hn⟩ := mem_iUnion.mp (show p.2 ∈ ⋃ n, disjointed (spanningSets η) n by
      rw [iUnion_disjointed,iUnion_spanningSets]
      exact mem_univ _)
    refine mem_iUnion.mpr ⟨n,⟨mem_univ _,hn⟩,?_⟩
    rw [h n]
    exact ⟨⟨mem_univ _,disjointed_subset _ _ hn⟩,hp⟩

/-- All finite-intensity evaluations of the full decoded support are
Poisson counts, with their joint disjoint-set laws, on a single standard
Borel space. No simultaneous selection over uncountably many sets is used. -/
theorem chainRecord_input (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A) :
    Nonempty (Dual.Input (P.map (chainRecord I)) ((volume.restrict (Ioc 0 v)).prod η)
      (recordPoints η)) := by
  let μ := (volume.restrict (Ioc 0 v)).prod η
  let R := chainRecord I
  let C (B : Set (ℝ × M)) := Dual.natMass ∘ recordMass η B
  have mr := (chainRecord_exact I).1
  letI : IsProbabilityMeasure (P.map (chainRecord I)) :=
    ⟨by rw [Measure.map_apply mr MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have mc (B) (mb : MeasurableSet B) : Measurable (C B) :=
    Dual.measurable_natMass.comp (recordMass_measurable η mb)
  have raw (B) (mb : MeasurableSet B) (fb : μ B ≠ ∞) :
      ∀ᵐ ω ∂P, recordMass η B (R ω) = (I.count B ω : ℝ≥0∞) := by
    filter_upwards [recordPoints_exact I,I.version B mb fb] with ω h hw
    change recordMass η B (chainRecord I ω) = _
    rw [← recordMass_exact,h,hw]
  have eq (B) (mb : MeasurableSet B) (fb : μ B ≠ ∞) : (C B ∘ R) =ᵐ[P] I.count B := by
    filter_upwards [raw B mb fb] with ω h
    exact (congrArg Dual.natMass h).trans (Dual.natMass_cast _)
  have push (B) (mb : MeasurableSet B) (fb : μ B ≠ ∞) :
      (P.map (chainRecord I)).map (C B) = P.map (I.count B) :=
    (Measure.map_map (mc B mb) mr).trans (Measure.map_congr (eq B mb fb))
  refine ⟨⟨C,fun B mb _ => mc B mb,?_,fun B mb fb => (push B mb fb).trans (I.law B mb fb),?_⟩⟩
  · intro B mb fb
    simp only [recordMass_exact]
    apply (ae_map_iff mr.aemeasurable (measurableSet_eq_fun (recordMass_measurable η mb)
      ((Measurable.of_discrete (f := fun k : ℕ => (k : ℝ≥0∞))).comp (mc B mb)))).mpr
    filter_upwards [raw B mb fb,eq B mb fb] with ω h he
    exact h.trans (congrArg (fun k : ℕ => (k : ℝ≥0∞)) he.symm)
  · intro n B mb fb hd
    have hm : Measurable (fun z i => C (B i) z) :=
      measurable_pi_iff.mpr fun i => mc (B i) (mb i)
    apply (iIndepFun_iff_map_fun_eq_pi_map (fun i => (mc (B i) (mb i)).aemeasurable)).mpr
    rw [Measure.map_map hm mr]
    have he : (fun ω i => C (B i) (R ω)) =ᵐ[P] (fun ω i => I.count (B i) ω) := by
      filter_upwards [ae_all_iff.mpr fun i => eq (B i) (mb i) (fb i)] with ω hω
      exact funext hω
    refine (Measure.map_congr he).trans ?_
    rw [(I.disj n B mb fb hd).map_fun_eq_pi_map
      (fun i => (I.meas (B i) (mb i) (fb i)).aemeasurable)]
    exact congrArg Measure.pi (funext fun i => (push (B i) (mb i) (fb i)).symm)

end SHEUnified
