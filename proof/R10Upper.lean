import R10Geometry
import DS5ShiftLaw

/- Isolated source projection of the L09 R24 upper switch. Renamed only to avoid
   a duplicate when used together with the L09 graph. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First
open scoped NNReal ENNReal Classical
namespace DotCM.Fields.R24
set_option maxHeartbeats 2300000
namespace Trace
variable {S : Set Input}
def extend (T : S → S) (x : Input) : Input :=
  if hx : x ∈ S then (T ⟨x,hx⟩).val else x

end Trace

namespace Push
variable {a : Index} {W : Window a} {ν : Input} {p : Point}
def untilTime (W : Window a) (t : ℝ≥0) : Set Point := W.carrier ∩ {p | p.1 ≤ t}
theorem until_meas (W : Window a) (t : ℝ≥0) : MeasurableSet (untilTime W t) :=
  W.measurable.inter (measurableSet_le measurable_fst measurable_const)

def Solo (W : Window a) (ν : Input) (p : Point) : Prop :=
  p ∈ W.carrier ∧ ν {p} = 1 ∧ ∃ t > p.1, ν (untilTime W t \ {p}) = 0

def ready (W : Window a) := {ν : Input | ν W.carrier = 0 ∨ ∃ p, Solo W ν p}

theorem Solo.ne (h : Solo W ν p) : ν W.carrier ≠ 0 :=
  fun e => one_ne_zero (h.2.1.symm.trans (measure_mono_null (singleton_subset_iff.mpr h.1) e))

theorem Solo.only (h : Solo W ν p) {q : Point} (hq : q ∈ points ν W.carrier)
    (le : q.1 ≤ p.1) : q = p := by
  obtain ⟨t,ht,hn⟩ := h.2.2
  by_contra e
  exact hq.2 (measure_mono_null (show {q} ⊆ untilTime W t \ {p} from
    singleton_subset_iff.mpr ⟨⟨hq.1,le.trans ht.le⟩,e⟩) hn)

theorem Solo.select (h : Solo W ν p) : selector ν W.carrier = p := by
  have hp : p ∈ points ν W.carrier := ⟨h.1,h.2.1.trans_ne one_ne_zero⟩
  have ex : ∃ q, IsFirst ν W.carrier q := by
    refine ⟨p,hp,?_⟩
    intro q hq
    rcases le_total p.1 q.1 with le|le
    · exact le
    rw [h.only hq le]
  rw [selector,dite_eq_left ex]
  exact h.only (Classical.choose_spec ex).1 ((Classical.choose_spec ex).2 p hp)

theorem Solo.move (h : Solo W ν p) {q : Point} (mem : q ∈ W.carrier)
    (time : q.1 = p.1) : Solo W (DS5.First.replace ν p q) q := by
  obtain ⟨t,ht,hn⟩ := h.2.2
  have zero : ∀ S ⊆ untilTime W t, ν.restrict ({p}ᶜ : Set Point) S = 0 := by
    intro S le
    apply measure_mono_null le
    rw [Measure.restrict_apply (until_meas _ _)]
    exact hn
  have hq : q ∈ untilTime W t := ⟨mem,time.trans_le ht.le⟩
  refine ⟨mem,?_,t,time.trans_lt ht,?_⟩
  · rw [DS5.First.replace,add_apply,zero _ (singleton_subset_iff.mpr hq),zero_add]
    simp
  rw [DS5.First.replace,add_apply,zero _ sdiff_subset,zero_add,
    Measure.dirac_apply' _ ((until_meas _ _).diff (measurableSet_singleton q))]
  have out : q ∉ untilTime W t \ {q} := fun h => h.2 rfl
  rw [indicator_of_notMem out]

theorem isolate (good : Good ν W.carrier) (ne : ν W.carrier ≠ 0) :
    Solo W ν (selector ν W.carrier) := by
  let p := selector ν W.carrier
  have first : IsFirst ν W.carrier p := DS5.First.selected good ne
  have future : ∃ t > p.1, ∀ q ∈ points ν W.carrier, q.1 ≤ t → q = p := by
    let E := points ν W.carrier \ {p}
    by_cases he : E.Nonempty
    · have fin : E.Finite := (finite_points good).subset sdiff_subset
      obtain ⟨x,hx⟩ := he
      obtain ⟨q,hq',minq⟩ := fin.toFinset.exists_min_image Prod.fst
        ⟨x,fin.mem_toFinset.mpr hx⟩
      have hq := fin.mem_toFinset.mp hq'
      have lt : p.1 < q.1 := (first.2 q hq.1).lt_of_ne (fun e =>
        hq.2 (one_time good first.1.2 hq.1.2 e.symm))
      obtain ⟨t,ht,ht'⟩ := exists_between lt
      exact ⟨t,ht,fun z hz le => by
        by_contra h
        exact ht'.not_ge ((minq z (fin.mem_toFinset.mpr ⟨hz,h⟩)).trans le)⟩
    exact ⟨p.1+1,by simp,fun q hq _ => by
      by_contra h
      exact he ⟨q,hq,h⟩⟩
  obtain ⟨t,lt,uniq⟩ := future
  refine ⟨first.1.1,(atom good first.1.2).1,t,lt,?_⟩
  by_contra h
  obtain ⟨q,hq,nz⟩ := exists_atom good h
  exact hq.2 (uniq q ⟨hq.1.1,nz⟩ hq.1.2)

theorem ready_full (W : Window a) : ∀ᵐ ν ∂law a, ν ∈ ready W := by
  filter_upwards [samples (rawDriver a) W] with ν h
  by_cases he : ν W.carrier = 0
  · exact Or.inl he
  exact Or.inr ⟨_,isolate (W:=W) h he⟩

theorem actual_solo {x : ready W} (h : x.val W.carrier ≠ 0) :
    Solo W x.val (selector x.val W.carrier) := by
  obtain ⟨p,hp⟩ := x.property.resolve_left h
  rw [hp.select]
  exact hp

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
    ⟨DS5.First.replace x.val p (b.φ p),Or.inr ⟨b.φ p,hi.move (b.into p hi.1 h.2) (b.time p)⟩⟩
  else x

open DS5.Marks
variable {ε d : ℝ} {T : Set ℝ≥0} {X : Set ℝ}
def lowerAt (a : Index) (ε d : ℝ) : Set ℝ := {y | cdf a ε (y/d) < 1/2}
def bump (a : Index) (ε d : ℝ) (y : ℝ) := raiseMark a ε (y/d) * d
def shift (a : Index) (ε d : ℝ) (p : Point) := (p.1,p.2.1,bump a ε d p.2.2)
def low (a : Index) (ε d : ℝ) : Set Point :=
  (fun p : Point => p.2.2) ⁻¹' lowerAt a ε d

theorem lower_meas (a : Index) (ε d : ℝ) : MeasurableSet (lowerAt a ε d) :=
  ((cdf_meas a ε).comp (show Measurable (fun y : ℝ => y/d) by fun_prop)) measurableSet_Iio

theorem low_meas (a : Index) (ε d : ℝ) : MeasurableSet (low a ε d) :=
  (measurable_snd.comp measurable_snd) (lower_meas a ε d)

theorem bump_meas (a : Index) (ε d : ℝ) : Measurable (bump a ε d) := by
  have hm : Measurable (raiseMark a ε) :=
    (quantile_meas a ε).comp ((cdf_meas a ε).add_const (1/2:ℝ))
  exact (hm.comp (show Measurable (fun y : ℝ => y/d) by fun_prop)).mul_const d

theorem shift_meas (a : Index) (ε d : ℝ) : Measurable (shift a ε d) :=
  measurable_fst.prodMk ((measurable_fst.comp measurable_snd).prodMk
    ((bump_meas a ε d).comp (measurable_snd.comp measurable_snd)))

theorem bump_inside (he : 0 < ε) (hd : 0 < d) {y : ℝ}
    (hy : y ∈ bandAt ε d) (lo : y ∈ lowerAt a ε d) :
    bump a ε d y ∈ bandAt ε d ∧ y < bump a ε d y := by
  obtain ⟨inside,_,gap',_⟩ := raised_bounds a he (z:=y/d) hy lo
  constructor
  · change raiseMark a ε (y/d) * d / d ∈ DS5.Marks.band ε
    rw [mul_div_cancel_right₀ _ hd.ne']
    exact inside
  exact (div_lt_iff₀ hd).mp (sub_pos.mp ((gap_pos a he).trans_le gap'))

def up (W : Window a) (box : W.carrier = T ×ˢ (X ×ˢ bandAt ε d))
    (he : 0 < ε) (hd : 0 < d) : Switch W where
  L := low a ε d
  φ := shift a ε d
  mL := low_meas a ε d
  mφ := shift_meas a ε d
  time := fun _ => rfl
  into := by
    intro p hp lo
    rw [box] at hp ⊢
    exact ⟨hp.1,hp.2.1,(bump_inside he hd hp.2.2 (a:=a) lo).1⟩

open DotCM.Fields.R24.Trace
theorem Switch.replacement (b : Switch W) :
    ∀ᵐ ν ∂law a, let p := selector ν W.carrier
      (ν ∉ b.region → extend b.apply ν = ν) ∧
      (ν ∈ b.region → extend b.apply ν = DS5.First.replace ν p (b.φ p)) := by
  filter_upwards [ready_full W] with ν hv
  by_cases h : ν ∈ b.region <;> simp [DotCM.Fields.R24.Trace.extend,hv,Switch.apply,h]

def Switch.transform := lift a (DotCM.Fields.R24.Trace.extend b.apply)
def Switch.active := N a ⁻¹' b.region

def upper (a : Index) (r : ℝ≥0) (x ε h : ℝ) (he : 0 < ε) (hh : 0 < h) :=
  up (cell a r x ε h hh) (T:=times r h) (X:=spaces x h)
    (d:=h ^ (3/(2*a.val))) rfl he (Real.rpow_pos_of_pos hh _)

end Push

theorem actual_upper (i : Stable.Index) (t : ℝ≥0) (x ε h : ℝ) (he : 0 < ε) (hh : 0 < h) :
    originalSwap i t x ε h (Push.upper i t x ε h he hh).transform := by
  let b := Push.upper i t x ε h he hh
  exact lifted_change i t x ε h (Trace.extend b.apply) b.replacement

end DotCM.Fields.R24
#check @DotCM.Fields.R24.actual_upper
#print axioms DotCM.Fields.R24.actual_upper
