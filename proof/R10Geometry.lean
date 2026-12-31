import R10Lift
import R10Moment
/- Geometry declarations projected from the L09 R24 archive and DS5R16Cell.
   Namespaced separately to avoid the old production umbrella import. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Stable
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DotCM.Fields.R24
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State}
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.First (loc site old present τ)
open scoped Classical
open DS5.Config (Sample probLaw driver)
variable {t : ℝ≥0} {x : ℝ}

abbrev later (F : Filtration ℝ≥0 m) (s : ℝ≥0) :=
  Unified.Shift.filtration (τ:=fun _ => s) (isStoppingTime_const F s)

abbrev clock (F : Filtration ℝ≥0 m) (s : ℝ≥0) (hr : 0 < r) :=
  Unified.Local17.Zoom.changed (later F s) hr

abbrev markedAfter (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) :
    MarkedPRM i P (clock F s hr) :=
  Jump.scaledPRM (Unified.Shift.prm D s) hr x

theorem marked_read (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (z : Ω) {B : Set Stable.Point} (mb : MeasurableSet B) :
    (markedAfter D s hr x).N z B =
      D.N z (Unified.Shift.pushed s (Jump.rescale i r x ⁻¹' B)) := by
  change (Unified.Shift.shiftedMeasure D s z).map (Jump.rescale i r x) B = _
  rw [Measure.map_apply (Jump.rescale_meas i r x) mb,
    Unified.Shift.shiftedMeasure_eval D s z ((Jump.rescale_meas i r x) mb)]

theorem pushed_iff (s : ℝ≥0) (B : Set Point) (p : Point) :
    p ∈ Shift.pushed s B ↔ s < p.1 ∧ (p.1-s,p.2) ∈ B := by
  constructor
  · rintro ⟨q,⟨hb,ht⟩,rfl⟩
    simpa only [Shift.translate,lt_add_iff_pos_right,add_tsub_cancel_left,Prod.mk.eta] using
      And.intro (show 0 < q.1 from ht) hb
  rintro ⟨ht,hb⟩
  exact ⟨(p.1-s,p.2),⟨hb,tsub_pos_of_lt ht⟩,
    by simp only [Shift.translate,add_tsub_cancel_of_le ht.le,Prod.mk.eta]⟩

theorem jump_window (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (B : Set Point) (i : Stable.Index) :
    Jump.rescale i r x ⁻¹' Shift.pushed (s/r) B =
      Shift.pushed s (Jump.rescale i r x ⁻¹' B) := by
  ext ⟨t,y,z⟩
  simp only [mem_preimage,pushed_iff,Jump.rescale,Prod.map_apply,
    div_lt_div_iff_of_pos_right hr,← tsub_div]

abbrev normalizedMarks (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) :=
  Shift.randomPRM (Jump.scaledPRM D hr x) (τ:=fun _ => s/r) (at_stop (Local17.Zoom.changed F hr) (s/r))

theorem marked_N (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (z : Ω) :
    (normalizedMarks D s hr x).N z = (markedAfter D s hr x).N z := by
  ext B mb
  change Shift.shiftedMeasure (Jump.scaledPRM D hr x) (s/r) z B = _
  rw [Shift.shiftedMeasure_eval _ _ _ mb,marked_read _ _ _ _ _ mb]
  change (D.N z).map (Jump.rescale i r x) (Shift.pushed (s/r) B) = _
  rw [Measure.map_apply (Jump.rescale_meas i r x) (Shift.pushed_meas _ mb),jump_window s hr]

def restorePoint (s r : ℝ≥0) (x : ℝ) (i : Stable.Index) (p : Point) : Point :=
  (s+r*p.1,x+Real.sqrt r*p.2.1,Jump.markUnit i r*p.2.2)

theorem unit_pos (i : Stable.Index) (hr : 0 < r) : 0 < Jump.markUnit i r :=
  Real.rpow_pos_of_pos (NNReal.coe_pos.mpr hr) _

theorem restored_in (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (i : Stable.Index)
    (p : Point) (ht : 0 < p.1) (B : Set Point) :
    restorePoint s r x i p ∈ Shift.pushed s (Jump.rescale i r x ⁻¹' B) ↔ p ∈ B := by
  have hu := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hr)
  rw [pushed_iff]
  simp only [restorePoint,lt_add_iff_pos_right,mul_pos hr ht,true_and,mem_preimage,
    add_tsub_cancel_left,Jump.rescale,Prod.map_apply,mul_div_cancel_left₀ _ hr.ne',
    add_sub_cancel_left,mul_div_cancel_left₀ _ hu.ne',mul_div_cancel_left₀ _ (unit_pos i hr).ne',
    Prod.mk.eta]

def scaledU (s r : ℝ≥0) (k x : ℝ) (u : Paths.Field Ω) : Paths.Field Ω :=
  fun t => Local17.Zoom.field r k x u (s/r+t)

def bandAt (ε d : ℝ) : Set ℝ := (fun y => y/d) ⁻¹' DS5.Marks.band ε

def times (r : ℝ≥0) (h : ℝ) : Set ℝ≥0 :=
  NNReal.toReal ⁻¹' Icc ((r:ℝ)-h+h/4) ((r:ℝ)-h+h/2)
def spaces (x h : ℝ) := Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4)

def cell (a : Index) (r : ℝ≥0) (x ε h : ℝ) (hh : 0 < h) : Window a where
  carrier := times r h ×ˢ (spaces x h ×ˢ bandAt ε (h ^ (3/(2*a.val))))
  measurable := (measurable_coe_nnreal_real measurableSet_Icc).prod
    (measurableSet_Icc.prod ((show Measurable (fun y : ℝ => y / h ^ (3/(2*a.val))) by
      fun_prop) measurableSet_Icc))
  finite := by
    let d := h ^ (3/(2*a.val))
    have hd : 0 < d := Real.rpow_pos_of_pos hh _
    have ht : (volume : Measure ℝ).comap NNReal.toReal (times r h) < ∞ := by
      unfold times
      refine (Measure.comap_apply_le _ _
        (NNReal.continuous_coe.measurable measurableSet_Icc).nullMeasurableSet).trans_lt ?_
      exact (measure_mono (image_preimage_subset _ _)).trans_lt measure_Icc_lt_top
    have hz : marks a (bandAt ε d) < ∞ := by
      have sub : bandAt ε d ⊆ Ioi (d/2) := by
        intro z m
        have le : 1 ≤ z/d := m.1
        have := (le_div_iff₀ hd).mp le
        exact show d/2 < z by linarith
      apply (measure_mono sub).trans_lt
      rw [marks_above a (by positivity)]
      exact ENNReal.ofReal_lt_top
    rw [intensity_rectangle]
    exact ENNReal.mul_ne_top ht.ne (ENNReal.mul_ne_top measure_Icc_lt_top.ne hz.ne)

def projectPoint (s r : ℝ≥0) (x : ℝ) (i : Stable.Index) (p : Point) :=
  Jump.rescale i r x (p.1-s,p.2)

theorem back_project (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (i : Stable.Index)
    (p : Point) (hp : s ≤ p.1) :
    restorePoint s r x i (projectPoint s r x i p) = p := by
  rcases p with ⟨t,y,z⟩
  have hu := Real.sqrt_pos.mpr (NNReal.coe_pos.mpr hr)
  simp only [projectPoint,Jump.rescale,Prod.map_apply,restorePoint,mul_div_cancel₀ _ hr.ne',
    mul_div_cancel₀ _ hu.ne',mul_div_cancel₀ _ (unit_pos i hr).ne',add_tsub_cancel_of_le hp,
    add_sub_cancel] <;> congr 2 <;> ring

theorem lift_single (s : ℝ≥0) (hr : 0 < r) (x : ℝ) (i : Stable.Index)
    (p : Point) (hp : 0 < p.1) :
    Shift.pushed s (Jump.rescale i r x ⁻¹' {p}) = {restorePoint s r x i p} := by
  ext q
  constructor
  · rw [pushed_iff]
    rintro ⟨hq,e⟩
    change projectPoint s r x i q = p at e
    rw [← e,back_project s hr x i q hq.le]
    rfl
  rintro rfl
  exact (restored_in s hr x i p hp _).mpr rfl

theorem lift_cell (i : Stable.Index) (ht : h.toNNReal ≤ t) (hh : 0 < h) (x ε : ℝ) :
    Shift.pushed (t-h.toNNReal)
      (Jump.rescale i h.toNNReal x ⁻¹' (markBox i ε).carrier) =
      (cell i t x ε h hh).carrier := by
  have hs := Real.sqrt_pos.mpr hh
  have h₀ := NNReal.coe_sub ht
  rw [Real.coe_toNNReal _ hh.le] at h₀
  ext p
  rw [pushed_iff]
  have pos (ha : (t:ℝ)-h+h/4 ≤ p.1) : t-h.toNNReal < p.1 :=
    NNReal.coe_lt_coe.mp (by rw [h₀]; linarith)
  change (_ ∧ ((↑((p.1-(t-h.toNNReal))/h.toNNReal) : ℝ) ∈ Icc ((1:ℝ)/4) (1/2)) ∧
    (p.2.1-x)/Real.sqrt h.toNNReal ∈ Icc (-(1/4):ℝ) (1/4) ∧
    p.2.2 / (h.toNNReal:ℝ)^(3/(2*i.val)) ∈ Marks.band ε) ↔
    (p.1:ℝ) ∈ Icc ((t:ℝ)-h+h/4) ((t:ℝ)-h+h/2) ∧
    p.2.1 ∈ Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4) ∧
    p.2.2 / h^(3/(2*i.val)) ∈ Marks.band ε
  simp only [NNReal.coe_div,Real.coe_toNNReal h hh.le,mem_Icc,le_div_iff₀ hh,div_le_iff₀ hh,
    le_div_iff₀ hs,div_le_iff₀ hs]
  constructor
  · rintro ⟨e,⟨a,b⟩,⟨c,d⟩,f⟩
    rw [NNReal.coe_sub e.le,h₀] at a b
    exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,f⟩
  rintro ⟨⟨a,b⟩,⟨c,d⟩,f⟩
  rw [NNReal.coe_sub (pos a).le,h₀]
  exact ⟨pos a,⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,f⟩

theorem read_point (D : MarkedPRM i P F) (s : ℝ≥0) (hr : 0 < r) (x : ℝ)
    (z : Ω) (p : Point) (hp : 0 < p.1) :
    (normalizedMarks D s hr x).N z {p} = D.N z {restorePoint s r x i p} := by
  rw [marked_N,marked_read _ _ _ _ _ (measurableSet_singleton _),lift_single s hr x i p hp]

theorem physical_present (D : MarkedPRM i P F) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x ε : ℝ) :
    present (normalizedMarks D (t-h.toNNReal) (Real.toNNReal_pos.mpr hh) x) (markBox i ε) =
      present D (cell i t x ε h hh) := by
  ext z
  simp only [present,mem_setOf_eq,marked_N,marked_read _ _ _ _ _ (markBox i ε).measurable,
    lift_cell i ht hh x ε]

theorem physical_site (D : MarkedPRM i P F) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x ε : ℝ) :
    let s := t-h.toNNReal
    let J := normalizedMarks D s (Real.toNNReal_pos.mpr hh) x
    let W := cell i t x ε h hh
    ∀ᵐ z ∂P, z ∈ present D W →
      site D W z = restorePoint s h.toNNReal x i (site J (markBox i ε) z) := by
  intro s J W
  let V := markBox i ε
  have hr := Real.toNNReal_pos.mpr hh
  have box : Shift.pushed s (Jump.rescale i h.toNNReal x ⁻¹' V.carrier) = W.carrier :=
    lift_cell i ht hh x ε
  filter_upwards [First.samples D W,First.first_at J V] with z hd hj hz
  have hj' : z ∈ present J V := (physical_present D ht hh x ε).symm ▸ hz
  have hp := hj hj'
  let p := site J V z
  have mt := hp.2.1
  apply First.unique hd _ (First.selected hd hz)
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [← box]
    exact (restored_in s hr x i p mt _).mpr hp.1.1.1
  · rw [← read_point D s hr x z p mt]
    exact hp.1.1.2
  intro q hq
  have e := hq.1
  rw [← box,pushed_iff] at e
  let v := projectPoint s h.toNNReal x i q
  have mv : v ∈ V.carrier := e.2
  have tv : 0 < v.1 := div_pos (tsub_pos_of_lt e.1) hr
  have back : restorePoint s h.toNNReal x i v = q := back_project s hr x i q e.1.le
  have nz : J.N z {v} ≠ 0 := by
    rw [show J.N z {v} = _ from read_point D s hr x z v tv,back]
    exact hq.2
  have le := hp.1.2 v ⟨mv,nz⟩
  exact (add_le_add_right (mul_le_mul_of_nonneg_left le hr.le) s).trans_eq
    (congrArg Prod.fst back)

end DotCM.Fields.R24
#check @DotCM.Fields.R24.marked_read
#print axioms DotCM.Fields.R24.marked_read
#check @DotCM.Fields.R24.pushed_iff
#print axioms DotCM.Fields.R24.pushed_iff
#check @DotCM.Fields.R24.jump_window
#print axioms DotCM.Fields.R24.jump_window
#check @DotCM.Fields.R24.marked_N
#print axioms DotCM.Fields.R24.marked_N
#check @DotCM.Fields.R24.unit_pos
#print axioms DotCM.Fields.R24.unit_pos
#check @DotCM.Fields.R24.restored_in
#print axioms DotCM.Fields.R24.restored_in
#check @DotCM.Fields.R24.back_project
#print axioms DotCM.Fields.R24.back_project
#check @DotCM.Fields.R24.lift_single
#print axioms DotCM.Fields.R24.lift_single
#check @DotCM.Fields.R24.lift_cell
#print axioms DotCM.Fields.R24.lift_cell
#check @DotCM.Fields.R24.read_point
#print axioms DotCM.Fields.R24.read_point
#check @DotCM.Fields.R24.physical_present
#print axioms DotCM.Fields.R24.physical_present
#check @DotCM.Fields.R24.physical_site
#print axioms DotCM.Fields.R24.physical_site
