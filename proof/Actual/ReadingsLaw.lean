import Actual.PrefixLaw
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Slice
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace Driven
open scoped CompactlySupported
variable {t : ℝ≥0} {b : Scheme a}
variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]
open TopologicalSpace
variable {B : Type*} [TopologicalSpace B] [MetrizableSpace B] [MeasurableSpace B] [BorelSpace B]
    {X : ∀ n, Ωn n → B} {Z : Ω → B}

/-- An auxiliary deterministic bias converging to its value at the
limit can be appended, even on varying probability spaces. -/
theorem with_constant (law : TendstoInDistribution X atTop Z Pn P)
    {c : ℕ → ℝ} {d : ℝ} (hc : Tendsto c atTop (𝓝 d)) :
    TendstoInDistribution (fun n ω => (X n ω,c n)) atTop (fun ω => (Z ω,d)) Pn P := by
  let := metrizableSpaceMetric B
  refine graph_law law (fun _ => aemeasurable_const) aemeasurable_const ?_
  intro ε he η _
  refine ⟨fun _ => d,continuous_const,?_,?_⟩
  · filter_upwards [Metric.tendsto_nhds.mp hc ε he] with n hn
    rw [Real.dist_eq] at hn
    simp [hn.not_gt]
  simp [not_lt.mpr he.le]

theorem measure_countable : SecondCountableTopology (FiniteMeasure ℝ) :=
  readings_inducing.secondCountableTopology

attribute [local instance] measure_borel measure_countable

/-- Upgrade from all smooth readings including mass to the weak topology
of finite measures, keeping an arbitrary companion random element. -/
theorem joint_readings {M : ∀ n, Ωn n → FiniteMeasure ℝ} {R : Ω → FiniteMeasure ℝ}
    (hm : ∀ n, AEMeasurable (M n) (Pn n)) (hr : AEMeasurable R P)
    (law : TendstoInDistribution (fun n ω => (X n ω,readings (M n ω))) atTop
      (fun ω => (Z ω,readings (R ω))) Pn P) :
    TendstoInDistribution (fun n ω => (X n ω,M n ω)) atTop (fun ω => (Z ω,R ω)) Pn P := by
  let := metrizableSpaceMetric (B × ArrayR)
  have hy (n) := (law.forall_aemeasurable n).fst.prodMk (hm n)
  have hz := law.aemeasurable_limit.fst.prodMk hr
  refine ⟨hy,hz,tendsto_of_forall_isClosed_limsup_le' ?_⟩
  intro s hs
  have hi : Topology.IsInducing (Prod.map (id : B → B) readings) :=
    Topology.IsInducing.id.prodMap readings_inducing
  obtain ⟨u,hu,he⟩ := hi.isClosed_iff.mp hs
  simp only [Measure.coe_toProbabilityMeasure,
    Measure.map_apply_of_aemeasurable (hy _) hs.measurableSet,
    Measure.map_apply_of_aemeasurable hz hs.measurableSet]
  rw [← he]
  exact closed_limsup law hu

end SHEClosed.Actual.Slice
