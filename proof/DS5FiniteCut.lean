import Unified.L15Boundary.CutEvent
import DS5Success
import Mathlib.MeasureTheory.Function.ConditionalExpectation.LebesgueBochner
import G19KilledEvent

/-! The trial supplies local pairings through physical time 2.
    Its killed mass is a supermartingale on this interval.
    The deterministic time change holds both processes at the endpoint. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
open SHEUnified.PairFive.Repair SHEUnified.Group19.Killed DS5.Success
namespace DS5.Cut
set_option maxHeartbeats 990000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K A h : ℝ}
    (p : Trial P F q H a K A h)

def absTime (u : ℝ≥0) : ℝ≥0 := min (u + p.t) 2
theorem inside (u : ℝ≥0) : absTime p u ∈ Icc p.t 2 :=
  ⟨le_min (le_add_self) p.time,min_le_right ..⟩
theorem abs_mono : Monotone (absTime p) :=
  fun _ _ h => min_le_min (add_le_add_left h _) le_rfl
theorem before {u : ℝ≥0} (hu : u ≤ 2-p.t) : absTime p u = u+p.t :=
  min_eq_left ((add_le_add_left hu _).trans_eq (tsub_add_cancel_of_le p.time))
theorem init : absTime p 0 = p.t := (before p bot_le).trans (zero_add _)
theorem term : absTime p (2-p.t) = 2 :=
  (before p le_rfl).trans (tsub_add_cancel_of_le p.time)
theorem last : absTime p 2 = 2 := min_eq_right le_self_add
def filtration : Filtration ℝ≥0 m where
  seq u := F (absTime p u)
  mono' := F.mono'.comp (abs_mono p)
  le' _ := F.le _
def upper := p.M ∘ absTime p
def killed := p.mass ∘ absTime p

theorem mart : Martingale (upper p) (filtration p) P where
  stronglyAdapted u := p.mart.stronglyAdapted ⟨_,inside p u⟩
  condExp_ae_eq {i j} h := p.mart.condExp_ae_eq
    (show (⟨_,inside p i⟩ : Icc p.t (2:ℝ≥0)) ≤ ⟨_,inside p j⟩ from abs_mono p h)

theorem pos (u : ℝ≥0) : 0 ≤ᵐ[P] killed p u := by
  filter_upwards [p.xn _ (inside p u),p.endpoint _ (inside p u)] with w hw he
  exact (hw _ ⟨(inside p u).1,le_rfl⟩).trans_eq he

theorem int_mass (u : ℝ≥0) : Integrable (killed p u) P := by
  have e : p.X (absTime p u) (absTime p u) =ᵐ[P] killed p u := p.endpoint _ (inside p u)
  have hm := p.xm _ (inside p u) (absTime p u) ⟨(inside p u).1,le_rfl⟩
  have me := (hm.mono (F.le _) le_rfl).aestronglyMeasurable.congr e
  apply ((mart p).integrable u).mono' me
  filter_upwards [pos p u,p.dom _ (inside p u)] with w hn he
  rw [Real.norm_eq_abs,abs_of_nonneg hn]
  exact he

variable [F.IsComplete P]

theorem complete : (filtration p).IsComplete P :=
  ⟨fun _ h _ => Filtration.IsComplete.measurableSet_of_null (𝓕:=F) h _⟩

theorem super : Supermartingale (killed p) (filtration p) P where
  stronglyAdapted u := by
    apply Measurable.stronglyMeasurable
    intro B hB
    refine Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (𝓕:=F)
      (p.xm _ (inside p u) (absTime p u) ⟨(inside p u).1,le_rfl⟩ hB) ?_
    filter_upwards [p.endpoint _ (inside p u)] with w hw
    exact Iff.of_eq (congrArg (· ∈ B) hw.symm)
  integrable := int_mass p
  condExp_ae_le {i j} hij := by
    have ij := abs_mono p hij
    have hi := inside p i
    have hj := inside p j
    have hh := FarPair.condLocal hi.1 ij (p.xm _ hj _ ⟨hi.1,ij⟩)
      (p.loc _ hj) (p.xn _ hj)
    have he := p.endpoint _ hj
    have hj' : Integrable (p.X (absTime p j) (absTime p j)) P :=
      (int_mass p j).congr he.symm
    have hn : 0 ≤ᵐ[P] p.X (absTime p j) (absTime p j) :=
      (p.xn _ hj).mono fun w h => h _ ⟨hj.1,le_rfl⟩
    filter_upwards [hh,condLExp_ofReal (F (absTime p i)) hj' hn,
      condExp_congr_ae (m:=F (absTime p i)) he,p.bound _ hj _ ⟨hi.1,ij⟩,pos p i]
      with w hw he' ha hb hp
    simp only [he',ha] at hw
    exact (ENNReal.ofReal_le_ofReal_iff hp).mp
      (hw.trans (ENNReal.ofReal_le_ofReal hb))

theorem right (rc : Right P p.t 2 p.mass) : RC P (killed p) (2-p.t) := by
  filter_upwards [rc] with w hw
  intro t ht
  apply continuousWithinAt_Ioi_iff_Ici.mp
  have ht' : t+p.t < 2 :=
    (add_lt_add_left ht _).trans_eq (tsub_add_cancel_of_le p.time)
  have hx : Continuous (absTime p) := (continuous_id.add continuous_const).min continuous_const
  have eo : ContinuousWithinAt (fun s => p.mass s w) (Icc p.t 2 ∩ Ioi (absTime p t))
      (absTime p t) := hw _ (inside p t)
  refine eo.comp hx.continuousWithinAt ?_
  intro s hs
  refine ⟨inside p s,?_⟩
  change absTime p t < absTime p s
  rw [before p ht.le]
  exact lt_min (add_lt_add_left (show t < s from hs) _) ht'

#print axioms mart
#print axioms super
#print axioms right
end DS5.Cut
