import DS5R16Splice

/-! The cut is read by its physical end. On the canonical completed
    configuration filtration the whole edit is causal. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open DS5.Trace
open Group17.StableArray (countArray_factor futureArray futureArray_meas_eval countArray)
variable (b : Switch W)
def Switch.transform := lift a (DS5.Trace.extend b.apply)
def Switch.active := N a ⁻¹' b.region
def Switch.rate := ((stream W).restrict b.L).map b.φ ≤ stream W

theorem Switch.trace (rate : b.rate) : Assumptions a b.apply := by
  refine ⟨ready_full W,b.meas,b.causal,1+1,?_⟩
  intro B mb
  have sub : (DS5.Trace.extend b.apply ⁻¹' B) ≤ᵐ[law a]
      (((DS5.Trace.extend b.apply ⁻¹' B) ∩ b.region) ∪ B) := by
    filter_upwards [b.replacement] with ν he h
    by_cases hc : ν ∈ b.region
    · exact Or.inl ⟨h,hc⟩
    right
    change DS5.Trace.extend b.apply ν ∈ B at h
    rw [he.1 hc] at h
    exact h
  refine (measure_mono_ae sub).trans ((measure_union_le _ _).trans ?_)
  rw [ENNReal.coe_add,ENNReal.coe_one,add_mul,one_mul]
  simpa using add_le_add (b.cost rate B mb) (le_refl (law a B))

theorem Switch.active_meas {r : ℝ≥0} (before : ∀ p ∈ W.carrier, p.1 ≤ r) :
    MeasurableSet[F a r] b.active := by
  have obs := reads (I:=seenBy r) (fun _ h _ le => le.trans h)
    (measurableSet_le measurable_fst measurable_const) (time_counts W r) b.mL
  obtain ⟨B,mb,eq⟩ := obs
  have agree : ∀ᵐ x ∂probLaw a, (x ∈ b.active ↔ N a x ∈ B) := by
    change ∀ᵐ ν ∂law a, ν ∈ b.region ↔ ν ∈ B
    filter_upwards [ready_full W] with ν h
    let x : ready W := ⟨ν,h⟩
    have e : (ν ∈ B) ↔ x ∈ sees W (seenBy r) b.L := Set.ext_iff.mp eq x
    rw [e]
    exact ⟨fun hx => ⟨hx.1,before _ (actual_solo (x:=x) hx.1).1,hx.2⟩,
      fun hx => ⟨hx.1,hx.2.2⟩⟩
  rw [canonical a r]
  change MeasurableSet[⨅ s : Ioi r, Unified.Couple.augment (probLaw a)
      (DS5.Edited.counts (driver a) s.val)] b.active
  rintro _ ⟨_,⟨s,rfl⟩,rfl⟩
  have mono : rawCounts r ≤ rawCounts s.val := by
    unfold rawCounts
    apply iSup_le
    intro i
    exact le_iSup_of_le ⟨i.val,i.property.1,fun p hp => (i.property.2 p hp).trans s.property.le⟩ le_rfl
  refine ⟨N a ⁻¹' B,?_,agree⟩
  rw [rawCounts_eq]
  exact ⟨B,mono _ mb,rfl⟩

theorem Switch.outside {B : Set Point} (mb : MeasurableSet B)
    (no : ∀ p ∈ W.carrier, p ∉ B) (x : Sample a) :
    N a (b.transform x) B = N a x B := by
  change DS5.Trace.extend b.apply (N a x) B = N a x B
  by_cases hx : N a x ∈ ready W
  · let y : ready W := ⟨N a x,hx⟩
    have out : y ∉ sees W univ (b.L ∩ B) := fun e =>
      no _ (actual_solo (x:=y) e.1).1 e.2.2.2
    have out' : y ∉ sees W univ (b.L ∩ b.φ ⁻¹' B) := fun e =>
      no _ (b.into _ (actual_solo (x:=y) e.1).1 e.2.2.1) e.2.2.2
    rw [DS5.Trace.extend,dif_pos hx]
    change (b.apply y).val B = y.val B
    rw [b.value y mb (I:=univ) (fun _ _ _ _ => mem_univ _) (subset_univ _),
      indicator_of_notMem out,indicator_of_notMem out',add_zero,tsub_zero]
  rw [DS5.Trace.extend,dif_neg hx]

theorem Switch.future (rate : b.rate) {r : ℝ≥0}
    (before : ∃ t : ℝ≥0, t < r ∧ ∀ p ∈ W.carrier, p.1 ≤ t) :
    ∀ᵐ x ∂probLaw a, futureArray (driver a) r (b.transform x) = futureArray (driver a) r x := by
  obtain ⟨t,lt,early⟩ := before
  obtain ⟨q,lo,hi⟩ := exists_rat_btwn (NNReal.coe_lt_coe.mpr lt)
  obtain ⟨f,_,rep⟩ := countArray_factor (driver a)
    (futureArray_meas_eval (driver a) r (c:=.future q)
      (fun _ h => hi.trans (NNReal.coe_lt_coe.mpr h)))
  filter_upwards [rep,(qmp (b.trace rate)).ae rep] with x hx hy
  change futureArray (driver a) r (b.transform x) = f (countArray (driver a) (.future q)
    (b.transform x)) at hy
  rw [hx,hy]
  apply congrArg f
  funext i
  let A := Group17.StableArray.asWindow a i
  have no : ∀ p ∈ W.carrier, p ∉ A.carrier := by
    intro p hp hB
    have h : (q:ℝ) < p.1 := (i.property.2.2.2.2.2 hB).1
    exact (lo.trans h).not_ge (NNReal.coe_le_coe.mpr (early p hp))
  change (count A (N a (b.transform x)) : ℝ) = count A (N a x)
  unfold count
  rw [b.outside A.measurable no]

#print axioms Switch.trace
#print axioms Switch.active_meas
#print axioms Switch.outside
#print axioms Switch.future
end DS5.Push
