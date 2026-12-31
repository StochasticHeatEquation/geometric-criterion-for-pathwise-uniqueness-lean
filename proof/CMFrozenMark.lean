import CMMarkCut

/-! Marked reader on the unedited future array with the physical
cut statistics held fixed. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal Topology
namespace DotCM.Gate
open Classical
variable {a : Index}
open Unified Unified.Local16 G23.JointLaw
open Unified.Local17.Zoom.Jump
open DS5.Moments (markBox timeBox spaceBox)
variable {s h : ℝ≥0} {x c : ℝ}
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
open SHEUnified.Group22.PathReader (fromPath fromPath_measurable leftDensity reader
  samples_limit cellRead_limit)
open DotCM.Mix (Data0 frozenField atCutField CutBounds boxPower)
open DS5.Freeze (Averaged)
open DS5.Physical (HeatBox)
open Unified.Local17
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {γ q l L H : ℝ} {b : Strong.Fixed a.val} {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    {w : MarkedData → ℝ}

def markCode (r : Strong.Reader MarkedData) (h : ℝ≥0) (k x : ℝ)
    (p : (Data0 × MarkedData) × DS5.Box.XY) : ℝ :=
  if 0 < p.1.1.2 then
    (h:ℝ)^(-k) * (fromPath (h*p.2.1) (r (p.1.1.1,p.1.2)).val
      (x+Real.sqrt h*p.2.2) : ℝ)
  else 0

theorem markCode_nonneg (r : Strong.Reader MarkedData) (h : ℝ≥0) (k x : ℝ)
    (p : (Data0 × MarkedData) × DS5.Box.XY) : 0 ≤ markCode r h k x p := by
  unfold markCode
  split <;> positivity

theorem markCode_meas (mr : Measurable r) (h : ℝ≥0) (k x : ℝ) :
    Measurable (markCode r h k x) := by
  have m₁ : Measurable (fun p : (Data0 × MarkedData) × DS5.Box.XY =>
      (r (p.1.1.1,p.1.2)).val) :=
    measurable_subtypeVal.comp (mr.comp (measurable_fst.fst.fst.prodMk measurable_fst.snd))
  have m₂ : Measurable (fun p : (Data0 × MarkedData) × DS5.Box.XY =>
      ((h*p.2.1,(r (p.1.1.1,p.1.2)).val),x+Real.sqrt h*p.2.2)) :=
    ((measurable_const.mul measurable_snd.fst).prodMk m₁).prodMk
      (measurable_const.add (measurable_const.mul measurable_snd.snd))
  have m₃ : Measurable (fun p : (Data0 × MarkedData) × DS5.Box.XY => p.1.1.2) :=
    measurable_fst.fst.snd
  exact Measurable.ite (measurableSet_lt measurable_const m₃)
    ((measurable_const (a:=((h:ℝ)^(-k)))).mul
      ((fromPath_measurable.comp m₂).coe_nnreal_real)) measurable_const

variable [F.IsComplete P] [F.IsRightContinuous] (D : MarkedPRM a P F)

omit [IsProbabilityMeasure ρ] in
theorem marked_box_fixed (ha : RootAux.Admissible a.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=a) b.regular γ) ρ K r)
    (heat : HeatBox L l H) (hq : 1 ≤ q) (hq' : q < a.val) (hh : 0 < h)
    (x : ℝ) (z : Data0) (hz : 0 < z.2)
    (hbox : Physical.focus h (Physical.powerIndex a.val γ) x z.1 ∈ Local18.box L) :
    let k := Physical.powerIndex a.val γ
    let v := frozenField (markCode r h k x) (fullArray D .all) z
    Averaged P v l H ∧ Averaged P (fun p => v p ^ q) 0 (boxPower a.val γ q L) := by
  intro k v
  have y := Strong.realize_marked D z.1 (b:=b) ha hr
  have j := DotCM.Mix.zoom_marked_path (b:=b) hh x y
  let X := fun t ω => atState r z.1 t (fullArray D .all ω)
  have e : v = DS5.Box.fld (Zoom.field h k x (leftDensity X)) := by
    funext p
    unfold v frozenField markCode DS5.Box.fld
    rw [if_pos hz,Zoom.field_coe hh]
    rfl
  rw [e]
  exact ⟨DS5.Physical.first_mean (d:=.marked (scaledPRM D hh x))
      (c:=(DotCM.Mix.zoomFixed b hh k x).scheme) j hbox heat,
    DS5.Physical.power_mean (d:=.marked (scaledPRM D hh x))
      (c:=(DotCM.Mix.zoomFixed b hh k x).scheme) j hbox hq hq'⟩

end DotCM.Gate
#check @DotCM.Gate.markCode_nonneg
#print axioms DotCM.Gate.markCode_nonneg
#check @DotCM.Gate.markCode_meas
#print axioms DotCM.Gate.markCode_meas
#check @DotCM.Gate.marked_box_fixed
#print axioms DotCM.Gate.marked_box_fixed
