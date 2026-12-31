import G19Protected
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit TopologicalSpace
open Slab
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {A : Ω → ArrayR}

abbrev Archive := Space × ArrayR × (ℕ → Space)
abbrev Batch := Archive × Space
def trackCode (u : Paths.Field Ω) (v : ℕ → Paths.Field Ω) (A : Ω → ArrayR)
    (w : Ω) : Archive := (path u w,A w,fun n => path (v n) w)
def fieldsOf (e : Batch) : Space × Space := (e.1.1,e.2)
def cellsOf (e : Batch) : ArrayR := e.1.2.1
abbrev samples (u : Paths.Field Ω) (v : ℕ → Paths.Field Ω) (A : Ω → ArrayR)
    (k : ℕ → ℕ) (n : ℕ) := joinSample (trackCode u v A) (path (v (k n)))

structure StageFields (P : Measure Ω) (F : Filtration ℝ≥0 m) (v : ℕ → Paths.Field Ω) : Prop where
  pred : ∀ n, Paths.PredictableField F.predictable (v n)
  localCost : ∀ n, LocalField P (v n)
  tight : TightRV (fun _ => P) (fun n => path (v n))

variable (pu : Paths.PredictableField F.predictable u) (lu : LocalField P u)
  (hv : StageFields P F v)

local instance batch_metric : MetricSpace Batch := TopologicalSpace.metrizableSpaceMetric Batch
include pu lu hv in
theorem observe_joint (ma : Measurable A) :
    ∃ (Λ : Type w) (l : MeasurableSpace Λ) (Q : Measure Λ)
      (_ : IsProbabilityMeasure Q) (J : Filtration ℝ≥0 l) (_ : J.IsComplete Q)
      (_ : J.IsRightContinuous) (p : Λ → Ω) (Z : Λ → Space) (k : ℕ → ℕ),
      Protects P F Q J p ∧
      Observation P F Q J (samples u v A k) (joinSample (trackCode u v A ∘ p) Z)
        fieldsOf k cellsOf (fun _ => u) (v ∘ k) (Inclusion.field p u) (display Z) := by
  haveI : Nonempty Space := ⟨path (0 : Paths.Field Unit) ()⟩
  have ru := limit_rep pu lu
  have rv (n) := limit_rep (hv.pred n) (hv.localCost n)
  have mu := path_meas pu ru
  have mv (n) := path_meas (hv.pred n) (rv n)
  have me : Measurable (trackCode u v A) :=
    mu.prodMk (ma.prodMk (Measurable.of_eval mv))
  have cd (n) : ∃ c : Archive → Space, Measurable c ∧ path (v n) = c ∘ trackCode u v A :=
    ⟨fun e => e.2.2 n,(measurable_pi_apply n).comp measurable_snd.snd,rfl⟩
  obtain ⟨Λ,l,Q,hq,cq,p,Z,k,hp,hz,hk,ev,law⟩ :=
    extend_law (X:=fun n => path (v n)) me mv cd hv.tight
  let J := usual Q (mixed F hp.measurable hz)
  have prot := protect_limit hp hz (fun i => hv.pred (k i)) (fun i => rv (k i)) ev
  obtain ⟨pz,rz⟩ := limit_display (Q:=Q) hp.measurable hz F
  exact ⟨Λ,l,Q,hq,J,inferInstance,inferInstance,p,Z,k,prot,
    continuous_fst.fst.prodMk continuous_snd,continuous_fst.snd.fst,hk.tendsto_atTop,law,
    fun i => ⟨pu,hv.pred (k i),ru,rv (k i)⟩,
    prot.toRetains.predField pu,pz,hp.quasiMeasurePreserving.ae ru,rz⟩

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.Archive
#print axioms SHEUnified.Group19.Triangle.Archive
#check @SHEUnified.Group19.Triangle.Batch
#print axioms SHEUnified.Group19.Triangle.Batch
#check @SHEUnified.Group19.Triangle.trackCode
#print axioms SHEUnified.Group19.Triangle.trackCode
#check @SHEUnified.Group19.Triangle.fieldsOf
#print axioms SHEUnified.Group19.Triangle.fieldsOf
#check @SHEUnified.Group19.Triangle.cellsOf
#print axioms SHEUnified.Group19.Triangle.cellsOf
#check @SHEUnified.Group19.Triangle.samples
#print axioms SHEUnified.Group19.Triangle.samples
#check @SHEUnified.Group19.Triangle.StageFields
#print axioms SHEUnified.Group19.Triangle.StageFields
#check @SHEUnified.Group19.Triangle.observe_joint
#print axioms SHEUnified.Group19.Triangle.observe_joint

