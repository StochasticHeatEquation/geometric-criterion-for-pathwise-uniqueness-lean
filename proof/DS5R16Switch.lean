import DS5R16ReadFirst
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open DS5.Trace

structure Switch (W : Window a) where
  L : Set Point
  φ : Point → Point
  mL : MeasurableSet L
  mφ : Measurable φ
  time : ∀ p, (φ p).1 = p.1
  into : ∀ p ∈ W.carrier, p ∈ L → φ p ∈ W.carrier

variable (b : Switch W)
def Switch.region : Set Input :=
  {ν | ν W.carrier ≠ 0 ∧ selector ν W.carrier ∈ b.L}

def Switch.apply (x : ready W) : ready W :=
  if h : x.val ∈ b.region then
    let p := selector x.val W.carrier
    let hi := actual_solo (x:=x) h.1
    ⟨replace x.val p (b.φ p),Or.inr ⟨b.φ p,hi.move (b.into p hi.1 h.2) (b.time p)⟩⟩
  else x

theorem Switch.nullmeas : NullMeasurableSet b.region (law a) := by
  have e : (Subtype.val ⁻¹' b.region : Set (ready W)) = sees W univ b.L := by
    ext z
    simp [region,sees]
  have m : MeasurableSet (Subtype.val ⁻¹' b.region : Set (ready W)) :=
    e.symm ▸ reads (I:=univ) (fun _ _ _ _ => mem_univ _) MeasurableSet.univ (all_counts W) b.mL
  obtain ⟨A,ma,eq⟩ := m
  refine ⟨A,ma,?_⟩
  filter_upwards [ready_full W] with ν hν
  exact (Set.ext_iff.mp eq (⟨ν,hν⟩ : ready W)).symm

theorem Switch.value (x : ready W) {B I : Set Point} (mb : MeasurableSet B)
    (low : lowerTime I) (sub : B ⊆ I) :
    (b.apply x).val B = x.val B +
      (sees W I (b.L ∩ b.φ ⁻¹' B)).indicator (fun _ => (1:ℝ≥0∞)) x -
      (sees W I (b.L ∩ B)).indicator (fun _ => (1:ℝ≥0∞)) x := by
  let p := selector x.val W.carrier
  by_cases h : x.val ∈ b.region
  · have move : (b.apply x).val = replace x.val p (b.φ p) := by
      rw [Switch.apply,dif_pos h]
    have put : x ∈ sees W I (b.L ∩ b.φ ⁻¹' B) ↔ b.φ p ∈ B :=
      ⟨fun e => e.2.2.2,fun e => ⟨h.1,low _ (sub e) p (b.time p).ge,h.2,e⟩⟩
    have take : x ∈ sees W I (b.L ∩ B) ↔ p ∈ B :=
      ⟨fun e => e.2.2.2,fun e => ⟨h.1,sub e,h.2,e⟩⟩
    have eq := replace_id (actual_solo (x:=x) h.1).2.1 (b.φ p)
    have count := congrArg (fun ν : Input => ν B) eq
    change replace x.val p (b.φ p) B + Measure.dirac p B =
      x.val B + Measure.dirac (b.φ p) B at count
    have y : (sees W I (b.L ∩ b.φ ⁻¹' B)).indicator (fun _ => (1:ℝ≥0∞)) x =
        Measure.dirac (b.φ p) B := by rw [Measure.dirac_apply' _ mb]; simp [Set.indicator,put]
    have z : (sees W I (b.L ∩ B)).indicator (fun _ => (1:ℝ≥0∞)) x =
        Measure.dirac p B := by rw [Measure.dirac_apply' _ mb]; simp [Set.indicator,take]
    rw [move,y,z,← count,add_comm,ENNReal.add_sub_cancel_left (measure_ne_top _ _)]
  have u : x ∉ sees W I (b.L ∩ b.φ ⁻¹' B) := fun e => h ⟨e.1,e.2.2.1⟩
  have v : x ∉ sees W I (b.L ∩ B) := fun e => h ⟨e.1,e.2.2.1⟩
  rw [Switch.apply,dif_neg h,indicator_of_notMem u,indicator_of_notMem v,add_zero,tsub_zero]

theorem Switch.read {m : MeasurableSpace (ready W)} {I B : Set Point}
    (low : lowerTime I) (mi : MeasurableSet I) (obs : Counts W I m)
    (mb : MeasurableSet B) (sub : B ⊆ I) :
    Measurable[m] (fun x => (b.apply x).val B) := by
  letI : MeasurableSpace (ready W) := m
  have eq := funext fun x => b.value x mb low sub
  rw [eq]
  exact ((obs B mb sub).add (measurable_const.indicator
    (reads low mi obs (b.mL.inter (b.mφ mb))))).sub
    (measurable_const.indicator (reads low mi obs (b.mL.inter mb)))

theorem Switch.meas : Measurable b.apply := by
  apply Measurable.subtype_mk
  apply Measure.measurable_of_measurable_coe
  intro B mb
  exact b.read (I:=univ) (fun _ _ _ _ => mem_univ _) MeasurableSet.univ (all_counts W)
    mb (subset_univ _)

theorem Switch.causal (t : ℝ≥0) :
    Measurable[On (ready W) (rawCounts t),On (ready W) (rawCounts t)] b.apply := by
  rw [measurable_iff_comap_le]
  conv_lhs =>
    unfold On
    rw [MeasurableSpace.comap_comp]
    unfold rawCounts
    rw [MeasurableSpace.comap_iSup]
  apply iSup_le
  intro j
  rw [MeasurableSpace.comap_comp]
  exact (b.read (I:=seenBy t) (fun _ h _ le => le.trans h)
    (measurableSet_le measurable_fst measurable_const) (time_counts W t) j.property.1
    (fun p hp => j.property.2 p hp)).comap_le

#print axioms Switch.nullmeas
#print axioms Switch.meas
#print axioms Switch.causal
end DS5.Push
