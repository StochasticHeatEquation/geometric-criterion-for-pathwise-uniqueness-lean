import Unified.DotTakeover.FiniteEvolution.FiniteDetails
import Unified.DotTakeover.FiniteEvolution.FiniteEnergyAll
import Actual.PoissonSource
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace CompactlySupported
set_option maxHeartbeats 400000
noncomputable section
namespace SHEClosed.Actual.Takeover
open SheTheorem Stable Limit Driven PathSpace Tight Slice
attribute [local irreducible] stage X deterministic finiteRead marked finitePath
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {k : ℕ} {a γ : ℝ} {δ : Index}
variable [IsProbabilityMeasure P]
  (D : MarkedPRM δ P F) (L : Layer δ k) (μ : FiniteMeasure ℝ)
  (b : Scheme a) (hk : 0 < k)
  
/-- All clauses on an actual finite prelimit, not merely a distributional
limit. The identities use the original observed mark process and its
compensator, and the paper's smoothed start, not a replacement noise. -/
structure FiniteEvolutionData (u : Paths.Field Ω) (Y : Paths.Process Ω) : Prop where
  pred : Paths.PredictableField F.predictable u
  energy : ∀ T : ℝ≥0, (∫⁻ ω, ∫⁻ z : Plane,
    (ENNReal.ofReal (u z.1.toNNReal ω z.2 : ℝ))^2 ∂Clock.spaceTime T ∂P) < ∞
  densityMean : ∀ T : ℝ≥0, ∀ᵐ z ∂Clock.spaceTime T,
    Integrable (fun ω => (u z.1.toNNReal ω z.2 : ℝ)) P ∧
    (∫ ω, (u z.1.toNNReal ω z.2 : ℝ) ∂P) =
      HeatStart.evolve μ (z.1+1/(k:ℝ)) z.2
  adapted : Adapted F Y
  initial : ∀ ω, Y 0 ω = spread μ (by positivity : 0 < 1/(k:ℝ))
  path : ∀ᵐ ω ∂P, IsCadlag (fun t => Y t ω) ∧
    ∀ t : ℝ≥0, 0 < t →
      (Function.leftLim (fun r => Y r ω) t).toMeasure = Paths.densityMeasure (u t ω) ∧
      (Y t ω).toMeasure = Paths.densityMeasure (u t ω) +
        jumpMass (observed D L ω) (marked b γ k u ω) t
  weak : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ f g : ℝ →ᵇ ℝ, Probe f g →
    (∫ x, f x ∂Y t ω) = (∫ x, f x ∂Y 0 ω) +
      1/2 * (∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, (u s.toNNReal ω x:ℝ) * g x) +
      pre D L b γ u (block 0 t f) ω
  mean : ∀ t : ℝ≥0,
    P.bind (fun ω => (Y t ω).toMeasure) =
      (spread μ (by positivity : 0 < (t:ℝ)+1/(k:ℝ))).toMeasure

variable [F.IsComplete P] (h : Admissible a γ)

theorem stage_data :
    FiniteEvolutionData (γ:=γ) D L μ b hk
      (stage D L μ b hk h.range) (finitePath D L μ b hk h.range) := by
  refine ⟨stage_pred D L μ b hk h.range,stage_energy D L μ b hk h.range,?_,
    stage_adapted D L μ b hk h.range h,at_zero D L μ b hk h.range,
    stage_cadlag D L μ b hk h.range,stage_weak_density D L μ b hk h.range,
    stage_mean_measure D L μ b hk h.range h⟩
  intro T
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have hm : Clock.spaceTime T ≤ Clock.spaceTime n := by
    unfold Clock.spaceTime
    exact Measure.prod_mono (Measure.restrict_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hn)) le_rfl) le_rfl
  exact ae_mono hm (stage_mean_real D L μ b hk h n)

omit μ in
theorem finite_evolution_on_layer {I : Type*} (M : I → FiniteMeasure ℝ) :
    ∃ (u : I → Paths.Field Ω) (Y : I → Paths.Process Ω),
      (∀ i, u i = stage D L (M i) b hk h.range ∧
        Y i = finitePath D L (M i) b hk h.range ∧
        FiniteEvolutionData (γ:=γ) D L (M i) b hk (u i) (Y i)) ∧
      ∀ᵐ ω ∂P, ∀ i j, (M i).toMeasure ≤ (M j).toMeasure →
        ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, u i t ω x ≤ u j t ω x := by
  refine ⟨fun i => stage D L (M i) b hk h.range,
    fun i => finitePath D L (M i) b hk h.range,fun i => ⟨rfl,rfl,stage_data D L (M i) b hk h⟩,?_⟩
  filter_upwards [stage_order_all D L b hk h.range] with ω ho i j hij
  exact ho (M i) (M j) hij

-- Power-scheme original Gaussian prelimit, exactly 2 k² atoms of size 1/k.
omit L μ b h in
theorem finite_evolution_gaussian (hg : 1/(2:ℝ) ≤ γ) (hg' : γ < 1)
    {N : ℕ} (M : Fin N → FiniteMeasure ℝ) :
    let L := atomic δ hk
    select L (intensity δ) =
      ((volume : Measure ℝ).comap NNReal.toReal).prod
        (volume.prod (ENNReal.ofReal (2*(k:ℝ)^2) • Measure.dirac (1/(k:ℝ)))) ∧
    ∃ (u : Fin N → Paths.Field Ω) (Y : Fin N → Paths.Process Ω),
      (∀ i, u i = stage D L (M i) (.power (α:=2)) hk (white_range hg hg') ∧
        Y i = finitePath D L (M i) (.power (α:=2)) hk (white_range hg hg') ∧
        FiniteEvolutionData (γ:=γ) D L (M i) (.power (α:=2)) hk (u i) (Y i)) ∧
      ∀ᵐ ω ∂P, ∀ i j, (M i).toMeasure ≤ (M j).toMeasure →
        ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, u i t ω x ≤ u j t ω x := by
  exact ⟨atomic_intensity δ hk, finite_evolution_on_layer D (atomic δ hk)
    (.power (α:=2)) hk ⟨by norm_num,le_rfl,hg,hg'⟩ M⟩

-- Power-scheme original stable prelimit, exactly the [1/k,k] marks.
omit L μ b h in
theorem finite_evolution_stable (hg : 1/δ.val ≤ γ) (hg' : γ < 1)
    {N : ℕ} (M : Fin N → FiniteMeasure ℝ) :
    let L := truncated δ hk
    select L (intensity δ) =
      (intensity δ).restrict (univ ×ˢ univ ×ˢ Icc (1/(k:ℝ)) (k:ℝ)) ∧
    ∃ (u : Fin N → Paths.Field Ω) (Y : Fin N → Paths.Process Ω),
      (∀ i, u i = stage D L (M i) (.power (α:=δ.val)) hk (stable_range δ hg hg') ∧
        Y i = finitePath D L (M i) (.power (α:=δ.val)) hk (stable_range δ hg hg') ∧
        FiniteEvolutionData (γ:=γ) D L (M i) (.power (α:=δ.val)) hk (u i) (Y i)) ∧
      ∀ᵐ ω ∂P, ∀ i j, (M i).toMeasure ≤ (M j).toMeasure →
        ∀ t : ℝ≥0, 0 < t → ∀ x : ℝ, u i t ω x ≤ u j t ω x := by
  exact ⟨truncated_intensity δ hk, finite_evolution_on_layer D (truncated δ hk)
    (.power (α:=δ.val)) hk ⟨δ.property.1,δ.property.2.le,hg,hg'⟩ M⟩

#print axioms stage_data
#print axioms finite_evolution_on_layer
#print axioms finite_evolution_gaussian
#print axioms finite_evolution_stable
end SHEClosed.Actual.Takeover
