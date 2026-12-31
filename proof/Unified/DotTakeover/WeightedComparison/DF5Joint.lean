import VariationKernel
import Unified.Conditional
import Mathlib.Probability.Kernel.MeasurableIntegral

/-! Jointly measurable representatives for the original signed comparison.
    Each section is identified at every deterministic (s,x), for any fixed h > 0. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5

set_option maxHeartbeats 1200000


open SHEClosed.Conditional

theorem evolve_joint {S : Type*} [MeasurableSpace S] {A : S → FiniteMeasure ℝ}
    {r z : S → ℝ} (ma : Measurable A) (mr : Measurable r) (mz : Measurable z) :
    Measurable (fun p => HeatStart.evolve (A p) (r p) (z p)) := by
  let f (p : S) (y : ℝ) := heatKernel (r p) (z p - y)
  have mf : Measurable (Function.uncurry f) := by
    have mt : Measurable (fun p : S × ℝ => r p.1) := mr.comp measurable_fst
    have mx : Measurable (fun p : S × ℝ => z p.1 - p.2) :=
      (mz.comp measurable_fst).sub measurable_snd
    unfold Function.uncurry f heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const mt)
    · fun_prop
    · exact measurable_const
  have mn (n : ℕ) : Measurable (fun p => ∫ y, f p y ∂clipKernel ma n p) := by
    letI : IsFiniteKernel (clipKernel ma n) := clipFinite ma n
    exact (mf.stronglyMeasurable.integral_kernel_prod_right (κ := clipKernel ma n)).measurable
  apply measurable_of_tendsto_metrizable mn
  apply tendsto_pi_nhds.mpr
  intro p
  apply tendsto_const_nhds.congr'
  filter_upwards [clipEventually ma p] with n hn
  rw [hn] <;> rfl

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ : ℝ}

/-- The variation kernel is evaluated on two jointly measurable càdlàg versions.
    The predictable fields in the future are kept unchanged. -/
theorem raw_version (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (hh : 0 < h) (k : ℝ) :
    ∃ R : (ℝ × ℝ) → Ω → ℝ, Measurable (Function.uncurry R) ∧
      ∀ p, R p =ᵐ[P] rawError X Y u v p.1 h k p.2 := by
  obtain ⟨A,mA,cA,eA⟩ := cadlag_version P X (fun t => px.adapted.measurable) px.cadlag
  obtain ⟨B,mB,cB,eB⟩ := cadlag_version P Y (fun t => py.adapted.measurable) py.cadlag
  let R (p : ℝ × ℝ) := boxAverage h k (densityError A B u v p.1 h) p.2
  refine ⟨R,?_,?_⟩
  · let r (p : (((ℝ × ℝ) × Ω) × ℝ) × ℝ) := h * p.1.2
    let z (p : (((ℝ × ℝ) × Ω) × ℝ) × ℝ) := p.1.1.1.2 + Real.sqrt h * p.2
    let a (p : (((ℝ × ℝ) × Ω) × ℝ) × ℝ) := p.1.1.1.1
    let w (p : (((ℝ × ℝ) × Ω) × ℝ) × ℝ) := p.1.1.2
    have mr : Measurable r := by unfold r; fun_prop
    have mz : Measurable z := by unfold z; fun_prop
    have m₀ : Measurable (fun p : (((ℝ × ℝ) × Ω) × ℝ) × ℝ => (w p,a p)) := by unfold w a; fun_prop
    have m₁ : Measurable (fun p : (((ℝ × ℝ) × Ω) × ℝ) × ℝ => (((a p + r p).toNNReal,w p),z p)) := by
      unfold a w r z
      fun_prop
    have mv := variationMeas ((measurePathJoint A mA cA).comp m₀)
      ((measurePathJoint B mB cB).comp m₀)
    have mk := evolve_joint mv mr mz
    have md := (continuous_abs.measurable.comp (((ambientField px.predictable).comp m₁).sub
      ((ambientField py.predictable).comp m₁))).sub mk
    have mx : Measurable (fun p : (((ℝ × ℝ) × Ω) × ℝ) × ℝ => weight p.1.1.1.2) :=
      weightTest.continuous.measurable.comp measurable_fst.fst.fst.snd
    have mb := ((measurable_const (a := h^(-k))).div mx).mul
      ((weightTest.continuous.measurable.comp mz).mul md)
    letI := slabTimeProb
    letI := slabSpaceProb
    exact ((mb.stronglyMeasurable.integral_prod_right' (ν := slabSpace)).integral_prod_right'
      (ν := slabTime)).measurable
  intro p
  rw [rawEqualsBox X Y u v hh p.1 k p.2]
  filter_upwards [eA,eB] with w ea eb
  simp only [R,boxAverage,densityError,ea,eb]

/-- Extend the sectionwise L1 theorem across parameters for which a Bochner
    conditional expectation is defined to be zero. No uniform L1 bound is used. -/
theorem conditional_all {Z : Type*} [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    {R : Z → Ω → ℝ} {t : Z → ℝ≥0} (mt : Measurable t)
    (mr : Measurable (Function.uncurry R)) :
    ∃ E : Z × Ω → ℝ, Measurable E ∧ ∀ p, (fun w => E (p,w)) =ᵐ[P] P[R p | F (t p)] := by
  classical
  let U := {p | Integrable (R p) P}
  have mu : MeasurableSet U := _root_.measurableSet_integrable (μ := P) (f := R) mr.stronglyMeasurable
  let R' (p : Z) (w : Ω) := if p ∈ U then R p w else 0
  have mr' : Measurable (Function.uncurry R') :=
    Measurable.ite (mu.preimage measurable_fst) mr measurable_const
  have ir (p : Z) : Integrable (R' p) P := by
    by_cases hp : p ∈ U
    · simpa only [R',ite_true,hp] using (show Integrable (R p) P from hp)
    · simp only [R',hp,ite_false]
      exact integrable_const (0 : ℝ)
  obtain ⟨E,me,he⟩ := Unified.Conditional.conditionalField P F mt mr' ir
  refine ⟨E,me,fun p => (he p).trans ?_⟩
  by_cases hp : p ∈ U
  · have eq : R' p = R p := funext fun w => if_pos hp
    exact EventuallyEq.of_eq (congrArg (fun f : Ω → ℝ => P[f | F (t p)]) eq)
  · have hn : ¬ Integrable (R p) P := hp
    rw [condExp_of_not_integrable hn]
    have eq : R' p = 0 := funext fun w => if_neg hp
    exact EventuallyEq.of_eq (by rw [eq,condExp_zero])

theorem joint_error (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v) (hh : 0 < h) (k : ℝ) :
    ∃ E : ℝ → ℝ → Ω → ℝ, Measurable (fun p : (ℝ × ℝ) × Ω => E p.1.1 p.1.2 p.2) ∧
      ∀ s x, E s x =ᵐ[P] P[rawError X Y u v s h k x | F (s-400*h).toNNReal] := by
  obtain ⟨R,mr,er⟩ := raw_version px py hh k
  have mt : Measurable (fun p : ℝ × ℝ => (p.1-400*h).toNNReal) := by fun_prop
  obtain ⟨E,me,he⟩ := conditional_all P F mt mr
  exact ⟨fun s x w => E ((s,x),w),me,fun s x =>
    (he (s,x)).trans (condExp_congr_ae (er (s,x)))⟩

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.evolve_joint
#print axioms CriticalGeometry.DF5.evolve_joint
#check @CriticalGeometry.DF5.raw_version
#print axioms CriticalGeometry.DF5.raw_version
#check @CriticalGeometry.DF5.conditional_all
#print axioms CriticalGeometry.DF5.conditional_all
#check @CriticalGeometry.DF5.joint_error
#print axioms CriticalGeometry.DF5.joint_error
