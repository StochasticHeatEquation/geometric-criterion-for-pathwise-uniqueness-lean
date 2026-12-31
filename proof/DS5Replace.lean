import DS5Selector
import DS5Canonical

/-! Literal replacement of the first mark, on the original configuration
    space. Recover the modified mark and the branch from the two count arrays. -/
noncomputable section
open MeasureTheory Set Filter Unified Unified.Stable
open scoped NNReal ENNReal
open DS5.Edited
namespace DS5.First
set_option maxHeartbeats 1600000

def replace (N : Measure Point) (p q : Point) :=
  N.restrict ({p}ᶜ : Set Point) + Measure.dirac q

theorem replace_id {N : Measure Point} {p : Point} (hp : N {p} = 1) (q : Point) :
    replace N p q + Measure.dirac p = N + Measure.dirac q := by
  have h := Measure.restrict_compl_add_restrict (μ:=N) (measurableSet_singleton p)
  rw [Measure.restrict_singleton,hp,one_smul] at h
  rw [replace,add_right_comm,h]

theorem replaced_first {N : Measure Point} {E : Set Point} {p q : Point}
    (hp : IsFirst N E p) (hq : q ∈ E) (ht : q.1 = p.1) :
    IsFirst (replace N p q) E q := by
  have hit : replace N p q {q} ≠ 0 := by
    simp [replace,Measure.add_apply,Measure.dirac_apply' _ (measurableSet_singleton q)]
  refine ⟨⟨hq,hit⟩,?_⟩
  intro r hr
  by_cases er : r = q
  · subst r
    exact le_rfl
  have hn : N {r} ≠ 0 := by
    intro hz
    have hm : N.restrict ({p}ᶜ : Set Point) {r} = 0 :=
      le_zero_iff.mp ((Measure.restrict_apply_le _ _).trans hz.le)
    have hout : q ∉ ({r} : Set Point) := Ne.symm er
    apply hr.2
    rw [replace,Measure.add_apply,hm,Measure.dirac_apply' _ (measurableSet_singleton r),
      indicator_of_notMem hout,add_zero]
  exact ht.trans_le (hp.2 r ⟨hr.1,hn⟩)

theorem recorded {N : Measure Point} {E : Set Point} {p q : Point}
    (hp : IsFirst N E p) (hq : q ∈ E) (ht : q.1 = p.1)
    (hg : Good (replace N p q) E) : selector (replace N p q) E = q := by
  have hf := replaced_first hp hq ht
  have he : replace N p q E ≠ 0 :=
    fun hz => hf.1.2 (measure_mono_null (singleton_subset_iff.mpr hq) hz)
  exact unique hg hf (selected hg he)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index} (D : MarkedPRM a P F) (W : Window a)
  (T : Ω → Ω) (C : Set Ω) (w : Ω → ℝ)

def τ (ω : Ω) := (site D W ω).1
def loc (ω : Ω) := (site D W ω).2.1
def old (ω : Ω) := (site D W ω).2.2
def newMark (ω : Ω) := old D W (T ω)
def moved := {ω | old D W ω < newMark D W T ω}
def raised (ω : Ω) : Point := (τ D W ω,loc D W ω,w ω)

/-- The premise describes exactly the action of the input map on configurations.
    There is no assumption about the output path, its coefficient or its integral. -/
def Replaces : Prop :=
  ∀ᵐ ω ∂P, (ω ∉ C → D.N (T ω) = D.N ω) ∧ (ω ∈ C →
    ω ∈ present D W ∧ old D W ω < w ω ∧ raised D W w ω ∈ W.carrier ∧
    D.N (T ω) = replace (D.N ω) (site D W ω) (raised D W w ω))

variable {D W T C w}
theorem recover (ht : QuasiMeasurePreserving T P P) (he : Replaces D W T C w) :
    C =ᵐ[P] moved D W T ∧
    (∀ᵐ ω ∂P, ω ∈ C → newMark D W T ω = w ω) ∧
    Change D T (moved D W T) (τ D W) (loc D W) (old D W) (newMark D W T) := by
  have h : ∀ᵐ ω ∂P, (ω ∈ C ↔ ω ∈ moved D W T) ∧
      (ω ∈ C → newMark D W T ω = w ω) ∧
      (ω ∉ moved D W T → D.N (T ω) = D.N ω) ∧
      (ω ∈ moved D W T →
        0 < τ D W ω ∧ 0 < old D W ω ∧ old D W ω < newMark D W T ω ∧
        D.N (T ω) + Measure.dirac (site D W ω) =
          D.N ω + Measure.dirac (τ D W ω,loc D W ω,newMark D W T ω)) := by
    filter_upwards [he,first_at D W,ht.ae (samples D W)] with ω hω hfirst hout
    by_cases hc : ω ∈ C
    · obtain ⟨hh,hlt,hmem,heq⟩ := hω.2 hc
      obtain ⟨hp,htime,hpos,hmass⟩ := hfirst hh
      rw [heq] at hout
      have hi : site D W (T ω) = raised D W w ω := by
        change selector (D.N (T ω)) W.carrier = _
        rw [heq]
        exact recorded hp hmem rfl hout
      have hw : newMark D W T ω = w ω := congrArg (fun p : Point => p.2.2) hi
      have hb : ω ∈ moved D W T := hlt.trans_eq hw.symm
      refine ⟨iff_of_true hc hb,fun _ => hw,fun hn => (hn hb).elim,
        fun _ => ⟨htime,hpos,hb,?_⟩⟩
      rw [heq,hw]
      exact replace_id hmass (raised D W w ω)
    · have eq : newMark D W T ω = old D W ω := by
        simp only [newMark,old,site,hω.1 hc]
      have hb : ω ∉ moved D W T := fun hh => (ne_of_lt (show old D W ω < newMark D W T ω from hh)) eq.symm
      exact ⟨iff_of_false hc hb,fun h => (hc h).elim,fun _ => hω.1 hc,fun h => (hb h).elim⟩
  exact ⟨h.mono fun _ hh => hh.1,h.mono fun _ hh => hh.2.1,h.mono fun _ hh => hh.2.2⟩

variable [F.IsComplete P]
theorem moved_meas (D : MarkedPRM a P F) (W : Window a) (mt : Measurable T) :
    MeasurableSet (moved D W T) :=
  measurableSet_lt (site_meas D W).snd.snd ((site_meas D W).snd.snd.comp mt)

/-- The datum is the old predictable field, even at the jump itself. -/
def weight (D : MarkedPRM a P F) (W : Window a) (T : Ω → Ω)
    (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω) :=
  (moved D W T).indicator (impulse A ξ γ u (τ D W) (loc D W) (old D W) (newMark D W T))

theorem weight_meas (D : MarkedPRM a P F) (W : Window a) (mt : Measurable T)
    {A : Set ℝ} (ha : OrdConnected A) (ξ γ : ℝ) {u : Paths.Field Ω}
    (hu : Paths.PredictableField F.predictable u) :
    Measurable (weight D W T A ξ γ u) := by
  have hp : F.predictable ≤ (inferInstance : MeasurableSpace (ℝ≥0 × Ω)) :=
    measurableSpace_le_predictable_of_measurableSet
      (fun B h => (measurableSet_singleton _).prod (F.le _ B h))
      (fun t B h => measurableSet_Ioi.prod (F.le _ B h))
  have hfield : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono hp le_rfl) le_rfl
  have hs := site_meas D W
  have hval : Measurable (fun ω => (u (τ D W ω) ω (loc D W ω) : ℝ)) :=
    measurable_coe_nnreal_real.comp (hfield.comp
      ((hs.fst.prodMk measurable_id).prodMk hs.snd.fst))
  have hb : Measurable (fun ω => coeff A ξ γ (loc D W ω) (u (τ D W ω) ω (loc D W ω))) := by
    have hb' : Measurable (((loc D W) ⁻¹' A).indicator
        (fun ω => ((u (τ D W ω) ω (loc D W ω) : ℝ) + ξ)^γ - ξ^γ)) :=
      (((hval.add (show Measurable (fun _ : Ω => ξ) from measurable_const)).pow_const γ).sub
        measurable_const).indicator (hs.snd.fst ha.measurableSet)
    convert hb' using 1
    funext ω
    by_cases h : loc D W ω ∈ A <;> simp [coeff,h]
  exact (((hs.snd.snd.comp mt).sub hs.snd.snd).mul hb).indicator (moved_meas D W mt)

#print axioms replaced_first
#print axioms recorded
#print axioms recover
#print axioms moved_meas
#print axioms weight_meas
end DS5.First
