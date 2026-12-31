import Actual.SliceIdentity
import Actual.PathMeas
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

/-- One countable sequence, with mass at coordinate zero. -/
def family := Classical.choose smooth_dense

theorem dense_family : DenseTests family := (Classical.choose_spec smooth_dense).1

theorem smooth_family (i) : ContDiff ℝ (↑(⊤ : ℕ∞)) (family i) :=
  (Classical.choose_spec smooth_dense).2 i

def probe : ℕ → ℝ →ᵇ ℝ
  | 0 => 1
  | n+1 => (family (Nat.unpair n)).toBoundedContinuousFunction

def generator : ℕ → ℝ →ᵇ ℝ
  | 0 => 0
  | n+1 => second _ (smooth_family (Nat.unpair n))

theorem valid_probe (i) : Probe (probe i) (generator i) := by
  cases i with
  | zero => exact Or.inl ⟨rfl,rfl⟩
  | succ n => exact Or.inr ⟨_,smooth_family (Nat.unpair n),rfl,rfl⟩

def readings (M : FiniteMeasure ℝ) : ArrayR := fun i => ∫ x, probe i x ∂M

theorem read_mass (M : FiniteMeasure ℝ) : readings M 0 = M.toMeasure.real univ := by
  simp [readings,probe]

theorem read_test (M : FiniteMeasure ℝ) (j : ℕ × ℕ) :
    readings M (Nat.pair j.1 j.2+1) = ∫ x, family j x ∂M := by
  simp only [readings,probe,Nat.unpair_pair,Prod.mk.eta]
  rfl

theorem readings_meas : Measurable readings :=
  Measurable.of_eval (fun i => pairing_measurable (probe i))

theorem readings_cont : Continuous readings :=
  continuous_pi fun i => FiniteMeasure.continuous_iff_forall_continuous_integral.mp continuous_id (probe i)

/-- Weak convergence is exactly convergence in the induced topology.
In particular this implication needs no tightness assumption on means. -/
theorem readings_inducing : Topology.IsInducing readings := by
  apply Topology.isInducing_iff_nhds.mpr
  intro M
  refine le_antisymm (tendsto_iff_comap.mp (readings_cont.tendsto M)) ?_
  let l := comap readings (𝓝 (readings M))
  have h (i) : Tendsto (fun N => readings N i) l (𝓝 (readings M i)) :=
    ((continuous_apply i).tendsto (readings M)).comp (tendsto_comap (f:=readings))
  have ht : Tendsto id l (𝓝 M) := by
    refine dense_family.tendsto_weak ?_ (fun j => ?_)
    · simpa only [read_mass,id_eq] using h 0
    simpa only [read_test,id_eq] using h (Nat.pair j.1 j.2+1)
  exact tendsto_id'.mp ht

theorem measure_borel : BorelSpace (FiniteMeasure ℝ) := by
  have hopen : OpensMeasurableSpace (FiniteMeasure ℝ) := by
    refine ⟨?_⟩
    apply MeasurableSpace.generateFrom_le
    intro U hU
    obtain ⟨V,hV,rfl⟩ := readings_inducing.isOpen_iff.mp hU
    exact readings_meas hV.measurableSet
  refine ⟨le_antisymm ?_ hopen.borel_le⟩
  have h : @Measurable (FiniteMeasure ℝ) (FiniteMeasure ℝ) (borel _) _ id :=
    @measurable_weak_map (FiniteMeasure ℝ) _ (borel _) (@OpensMeasurableSpace.mk _ _ (borel _) le_rfl) id continuous_id
  exact fun _ he => h he

theorem measurable_readings {X : Ω → FiniteMeasure ℝ}
    (h : ∀ i, Measurable (fun ω => readings (X ω) i)) : Measurable X := by
  refine measurable_of_dense_tests dense_family X ?_ (fun j => ?_)
  · simpa only [read_mass] using h 0
  simpa only [read_test] using h (Nat.pair j.1 j.2+1)

end SHEClosed.Actual.Slice
