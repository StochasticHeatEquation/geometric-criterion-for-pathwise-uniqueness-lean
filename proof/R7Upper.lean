import R7Vector
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Zoom.Jump (markUnit)

def atomHeat (α : Stable.Index) (h : ℝ≥0) (c : ℝ) (u : Paths.Field Ω)
    (ω : Ω) (p : Point) (q : ℝ × ℝ) : ℝ :=
  if p.1 < q.1.toNNReal then atomWeight α h c u ω p *
    heatKernel (q.1-p.1) (p.2.1-q.2) else 0

def markHeat (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (u : Paths.Field Ω)
    (ω : Ω) (q : ℝ × ℝ) : ℝ :=
  Gate.sample N s hh x hc (fun z => atomHeat α h c u z.1 z.2 q) 0 ω

omit m [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem atom_jump_ae (α : Stable.Index) (h : ℝ≥0) (c : ℝ) (u : Paths.Field Ω)
    (ω : Ω) (p : Point) (t : ℝ≥0) :
    ∀ᵐ q ∂Clock.spaceTime t, atomJump α h c u ω p t q = atomHeat α h c u ω p q := by
  have he : ∀ᵐ y : ℝ, y ≠ t := by
    rw [ae_iff]
    simp
  have he' : ∀ᵐ q : ℝ × ℝ, q.1 ≠ t := Measure.quasiMeasurePreserving_fst.ae he
  rw [Conv.spaceTime_eq]
  filter_upwards [ae_restrict_of_ae he',
    ae_restrict_mem (measurableSet_Ioc.preimage (measurable_fst (β:=ℝ))),
    ae_restrict_of_ae (Conv.atom_ae t p.1 p.2.1),
    ae_restrict_of_ae (Lp.coeFn_smul (atomWeight α h c u ω p) (Conv.atom t p.1 p.2.1)),
    ae_restrict_of_ae (Lp.coeFn_zero ℝ 2 (volume : Measure (ℝ × ℝ)))] with q hq hm e g z
  have ht : q.1 < t := lt_of_le_of_ne hm.2 hq
  have eq : p.1 < q.1.toNNReal ↔ (p.1:ℝ) < q.1 := by
    rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hm.1.le]
  by_cases hp : p.1 ≤ t
  · rw [atomJump,ite_eq_left hp,g,Pi.smul_apply,smul_eq_mul,e,atomHeat]
    by_cases hu : (p.1:ℝ) < q.1 <;> simp [eq,ht,hu]
  · have hl : ¬ (p.1:ℝ) < q.1 := fun a => hp (NNReal.coe_le_coe.mp (a.trans ht).le)
    rw [atomJump,ite_eq_right hp,z,atomHeat,ite_eq_right (mt eq.mp hl)]
    rfl

theorem upper_mark (ha : RootAux.Admissible α.val γ)
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=α) b.regular γ) ρ K r)
    (p : Gate.Prepared N ρ r μ w s hh x hc L T) (t : ℝ≥0) :
    let v := leftDensity (Strong.track (upperReader N r μ L T))
    let V := amplitude b.scheme γ v
    ∃ J, Tail.Jump Conv.basis N (Conv.integrand t 1 V) 0 t univ J ∧
      ∀ᵐ ω ∂P, ∀ᵐ q ∂Clock.spaceTime t, (v q.1.toNNReal ω q.2 : ℝ) =
        HeatStart.evolve μ q.1 q.2 + markHeat N s hh x hc V ω q + J t ω q := by
  intro v V
  obtain ⟨M,J,j,H⟩ := marked_horizon N (b:=b) ha hr p t
  refine ⟨J,j,?_⟩
  filter_upwards [H] with ω hw
  by_cases hz : N.N ω ∈ Gate.beforeLow α s hh x hc
  · obtain ⟨m,hm,hl⟩ := hz
    have hv : Clock.spaceTime t ≤ (volume : Measure (ℝ × ℝ)) := by
      rw [Conv.spaceTime_eq]; exact Measure.restrict_le_self
    filter_upwards [hw.1,atom_jump_ae α h c V ω m t,
      ae_mono hv (Lp.coeFn_add (atomJump α h c V ω m t) (J t ω))] with q e d a
    rw [e,hw.2.2 m hm hl,a,Pi.add_apply,d,markHeat,Gate.sample_eq N s hh x hc _ 0 ω hm hl,add_assoc]
  · filter_upwards [hw.1] with q e
    rw [e,hw.2.1 hz]
    simp [markHeat,Gate.sample,hz]

end DotCM.Fields
#check @DotCM.Fields.atom_jump_ae
#print axioms DotCM.Fields.atom_jump_ae
#check @DotCM.Fields.upper_mark
#print axioms DotCM.Fields.upper_mark
