import R4Spatial
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Theory15.AfterCut
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {a γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

variable {h : ℝ≥0} {A : Set Ω}

theorem zoom_left (hh : 0 < h) (k x : ℝ)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (pu : Paths.PredictableField F.predictable u) (hu : Paths.RepresentsLeft P X u) :
    Paths.RepresentsLeft P (Zoom.process h k x X) (Zoom.field h k x u) := by
  have a := ((MeasurePreserving.id P).quasiMeasurePreserving.prodMap (Zoom.time_ac hh)).ae
    hu
  filter_upwards [a,Measure.quasiMeasurePreserving_fst.ae hc,
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem (measurableSet_Ioi (a:=(0:ℝ))))]
    with p hp hc ht
  change FiniteMeasure.toMeasure (Function.leftLim (fun t => X t p.1) ((h:ℝ)*p.2).toNNReal) =
    Paths.densityMeasure (u ((h:ℝ)*p.2).toNNReal p.1) at hp
  rw [Zoom.time_coe h (show 0 < p.2 from ht).le] at hp
  rw [Zoom.Jump.left hh k x (X:=X) (w:=p.1) hc (Real.toNNReal_pos.mpr ht)]
  exact Zoom.focus_density hh k x
    ((SHEClosed.Joint.predictable_measurable F pu).comp
      (show Measurable (fun y : ℝ => ((h*p.2.toNNReal,p.1),y)) by fun_prop)) hp


theorem focus_add (hh : 0 < h) (k x : ℝ) {p q z : State}
    (e : p.toMeasure + q.toMeasure = z.toMeasure) :
    (Physical.focus h k x p).toMeasure + (Physical.focus h k x q).toMeasure =
      (Physical.focus h k x z).toMeasure := by
  ext A hA
  rw [add_apply,Zoom.focus_apply hh k x p hA,Zoom.focus_apply hh k x q hA,
    Zoom.focus_apply hh k x z hA,← e,add_apply,mul_add]

theorem focus_excess (hh : 0 < h) (k x : ℝ) {p q : State} (hp : p.toMeasure ≤ q.toMeasure) :
    Physical.focus h k x (excess p q) = excess (Physical.focus h k x p) (Physical.focus h k x q) ∧
    (Physical.focus h k x p).toMeasure ≤ (Physical.focus h k x q).toMeasure := by
  have e := focus_add hh k x (p:=excess p q) (q:=p) (z:=q) (excess_add hp)
  refine ⟨Subtype.ext ?_, ?_⟩
  · change _ = (Physical.focus h k x q).toMeasure - (Physical.focus h k x p).toMeasure
    rw [← e,Measure.add_sub_cancel]
    rfl
  rw [← e]
  intro S
  rw [add_apply]
  exact le_add_self

theorem zoom_order (hh : 0 < h) (k x : ℝ)
    (ho : ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (X t ω).toMeasure ≤ (Y t ω).toMeasure) :
    ∀ᵐ ω ∂P, ω ∈ A → ∀ t, (Zoom.process h k x X t ω).toMeasure ≤
      (Zoom.process h k x Y t ω).toMeasure :=
  ho.mono fun _ o hω t => (focus_excess hh k x (o hω (h*t))).2

end DotCM.Fields
#check @DotCM.Fields.zoom_left
#print axioms DotCM.Fields.zoom_left
#check @DotCM.Fields.focus_add
#print axioms DotCM.Fields.focus_add
#check @DotCM.Fields.focus_excess
#print axioms DotCM.Fields.focus_excess
#check @DotCM.Fields.zoom_order
#print axioms DotCM.Fields.zoom_order
