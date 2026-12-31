import RigidClosure.PhysicalSlice

noncomputable section
open MeasureTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology CompactlySupported
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical
open Theory06.Vague (density positiveL1loc localL1 realVague valueY withinY transform)
universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s b S θ : ℝ} {Φ : FM → ℝ}
    {G : Measure ℝ → ℝ} {K : Law} {f : ℝ → ℝ}


open SHEClosed.Actual

/-- L05 upstream data have no common K_L or total mass bound. The
coefficient sequence and restart law are deliberately separate. -/
structure CommonRealization (i : Option Stable.Index) (γ : ℝ) where
  Ω : Type v
  [m : MeasurableSpace Ω]
  P : Measure Ω
  [pr : IsProbabilityMeasure P]
  F : Filtration ℝ≥0 m
  [rc : F.IsRightContinuous]
  [ic : F.IsComplete P]
  μ : FM
  ν : FM
  X : Paths.Process Ω
  U : Paths.Process Ω
  u : Paths.Field Ω
  v : Paths.Field Ω
  common : sameDriver i γ P F μ ν X U u v

attribute [local instance] CommonRealization.m CommonRealization.pr CommonRealization.rc
  CommonRealization.ic

def unbox (w : Pair.{v} i γ L) : CommonRealization.{v} i γ :=
  { Ω := w.Ω, m := w.m, P := w.P, pr := w.pr, F := w.F, rc := w.rc, ic := w.ic
    μ := w.μ, ν := w.ν, X := w.X, U := w.U, u := w.u, v := w.v, common := w.common }

def rawRecord (k s : ℝ) (w : CommonRealization.{v} i γ) (Q : ProbabilityMeasure PhysicalSlice) :=
  ∃ x : w.Ω → PhysicalSlice, Measurable x ∧ w.P.map x = (Q : Measure PhysicalSlice) ∧
    ∀ᵐ a ∂w.P, ∃ g h : ℝ → ℝ, positiveL1loc g ∧ positiveL1loc h ∧
      representsProfile (x a).1.1 g ∧ representsProfile (x a).1.2 h ∧
      density g = (zoomed k s w.X a : Measure ℝ) ∧
      density h = (zoomed k s w.U a : Measure ℝ) ∧
      ((x a).2.1:ℝ) = moment (zoomed k s w.X a) 128 ∧
      ((x a).2.2:ℝ) = moment (zoomed k s w.U a) 128

theorem records.to_raw {w : Pair.{v} i γ L} {Q : ProbabilityMeasure Slice}
    (h : records k s w Q) : rawRecord k s (unbox w) (Q.map ambientSlice) := by
  obtain ⟨x,hx,he,ha⟩ := h
  refine ⟨ambientSlice ∘ x,ambientSlice_cont.measurable.comp hx,?_,?_⟩
  · rw [ProbabilityMeasure.toMeasure_map,← he,Measure.map_map ambientSlice_cont.measurable hx]
    rfl
  filter_upwards [ha] with a hh
  refine ⟨read (x a).1.1,read (x a).1.2,read_pos _,read_pos _,
    read_cut _,read_cut _,hh.1,hh.2.1,?_,?_⟩
  · change (((x a).2.1).toNNReal:ℝ) = moment (zoomed k s w.X a) 128
    rw [hh.2.2.1]
    exact Real.coe_toNNReal _ (integral_nonneg (fun y => heatKernel_nonneg 128 y))
  · change (((x a).2.2).toNNReal:ℝ) = moment (zoomed k s w.U a) 128
    rw [hh.2.2.2]
    exact Real.coe_toNNReal _ (integral_nonneg (fun y => heatKernel_nonneg 128 y))

def originalSup (Φ : FM → ℝ) (k s t c : ℝ) (w : CommonRealization.{v} i γ) :=
  sSup ((fun r => ∫ a, |Φ (zoomed k r w.X a) - c * Φ (zoomed k r w.U a)| ∂w.P) '' Icc s t)

/-- Actual ambient-law contract with arbitrary representatives. The
conclusion uses a fixed smooth control and one specified limiting law. -/
def ambientIdentity (i : Option Stable.Index) (γ k : ℝ)
    (Φ : FM → ℝ) (G : Measure ℝ → ℝ) : Prop :=
  ∀ t ∈ Ioo (0:ℝ) 1, ∀ s ∈ Ioo (0:ℝ) t,
    ∀ (p : ℕ → CommonRealization.{v} i γ) (Q : ℕ → ProbabilityMeasure PhysicalSlice)
      (R : ProbabilityMeasure PhysicalSlice) (c : ℕ → ℝ) (d : ℝ),
    (∀ n, rawRecord k s (p n) (Q n)) → 0 < d → Tendsto c atTop (𝓝 d) →
    Tendsto (fun n => originalSup Φ k s t (c n) (p n)) atTop (𝓝 0) →
    Tendsto Q atTop (𝓝 R) →
    ∀ f, control f → ∀ᵐ z ∂(R : Measure PhysicalSlice),
      ∃ g h : ℝ → ℝ, representsProfile z.1.1 g ∧ representsProfile z.1.2 h ∧
        withinY (density g) z.2.1 ∧ withinY (density h) z.2.2 ∧
        G (density (transform γ f g)) = d * G (density (transform γ f h))

theorem ambientIdentity.to_fixed (h : ambientIdentity.{v} i γ k Φ G)
    (ht : t ∈ Ioo (0:ℝ) 1) : fixedControlOnLevels.{v} i γ L k t Φ G := by
  intro s hs p Q R c d recQ hd rat unif lim f hf m
  have eq := h t ht s hs (fun n => unbox (p n)) (fun n => (Q n).map ambientSlice)
    (R.map ambientSlice) c d (fun n => (recQ n).to_raw) hd rat unif (push_limit lim) f hf
  have qm : QuasiMeasurePreserving ambientSlice (R : Measure Slice)
      (R.map ambientSlice : Measure PhysicalSlice) :=
    ⟨ambientSlice_cont.measurable.aemeasurable,Measure.AbsolutelyContinuous.rfl⟩
  filter_upwards [qm.ae eq] with z hz
  intro _ _
  obtain ⟨g,u,hg,hu,_,_,he⟩ := hz
  rw [transform_measure_eq (p:=z.1.1) hg γ f,transform_measure_eq (p:=z.1.2) hu γ f] at he
  exact he

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.CommonRealization
#print axioms Unified.JointTransport.Rigidity.CommonRealization
#check @Unified.JointTransport.Rigidity.unbox
#print axioms Unified.JointTransport.Rigidity.unbox
#check @Unified.JointTransport.Rigidity.rawRecord
#print axioms Unified.JointTransport.Rigidity.rawRecord
#check @Unified.JointTransport.Rigidity.records.to_raw
#print axioms Unified.JointTransport.Rigidity.records.to_raw
#check @Unified.JointTransport.Rigidity.originalSup
#print axioms Unified.JointTransport.Rigidity.originalSup
#check @Unified.JointTransport.Rigidity.ambientIdentity
#print axioms Unified.JointTransport.Rigidity.ambientIdentity
#check @Unified.JointTransport.Rigidity.ambientIdentity.to_fixed
#print axioms Unified.JointTransport.Rigidity.ambientIdentity.to_fixed
