import Unified.RenewPaths
import Unified.HolderChainGrid

/-!
Scaling paths to mass at most one for the moment estimate only.
The rescaled objects retain the path and density clauses. This does
not assert that they solve the original stochastic equation.
-/
noncomputable section
open MeasureTheory Set Filter Topology
open Unified.Shift Unified.Paths
open scoped NNReal ENNReal

namespace Unified.Local18

local notation "FM" => FiniteMeasure ℝ

theorem measurable_scale (r : ℝ≥0) : Measurable (fun η : FM => r • η) := by
  have hm : Measurable (fun η : FM => r • (η : Measure ℝ)) := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    exact measurable_const.mul ((Measure.measurable_coe hs).comp measurable_subtypeVal)
  exact hm.subtype_mk

theorem density_scale (r : ℝ≥0) (v : ℝ → ℝ≥0) :
    densityMeasure (fun x => r * v x) = r • densityMeasure v := by
  simp only [densityMeasure, ENNReal.coe_mul]
  exact withDensity_smul' (μ := (volume : Measure ℝ)) (r : ℝ≥0∞)
    (fun x => (v x : ℝ≥0∞)) ENNReal.coe_ne_top

theorem evolve_scale (r : ℝ≥0) (η : FM) (t x : ℝ) :
    HeatStart.evolve (r • η) t x = (r : ℝ) * HeatStart.evolve η t x := by
  rw [HeatStart.evolve, HeatStart.evolve, FiniteMeasure.toMeasure_smul,
    integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Process Ω} {u : Paths.Field Ω}
    {a : ℝ} {ξ : Ω → FM}

def scaledX (r : ℝ≥0) (X : Process Ω) : Process Ω := fun t ω => r • X t ω
def scaledU (r : ℝ≥0) (u : Paths.Field Ω) : Paths.Field Ω := fun t ω x => r * u t ω x

theorem fixed_scale (r : ℝ≥0) (hf : Fixed X P) : Fixed (scaledX r X) P := by
  intro t ht
  obtain ⟨v, mv, av⟩ := hf t ht
  refine ⟨fun ω x => r * v ω x, fun x => measurable_const.mul (mv x), ?_⟩
  filter_upwards [av] with ω h
  refine ⟨continuous_const.mul h.1, ?_⟩
  rw [scaledX, FiniteMeasure.toMeasure_smul, h.2, density_scale]

theorem paths_scale [IsProbabilityMeasure P] (r : ℝ≥0) (h : RandomPaths P F a ξ X u) :
    RandomPaths P F a (fun ω => r • ξ ω) (scaledX r X) (scaledU r u) := by
  refine ⟨fun t => (measurable_scale r).comp (h.adapted t),
    h.initial.mono fun ω hω => congrArg (fun η : FM => r • η) hω,
    h.cadlag.mono fun _ hω => hω.const_smul r,
    fun ha => (h.gaussian ha).mono fun _ hω => hω.const_smul r,
    measurable_const.mul h.predictable, ?_⟩
  have h1 : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))), IsCadlag (fun t => X t p.1) :=
    Measure.quasiMeasurePreserving_fst.ae h.cadlag
  have h2 : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))), 0 < p.2 :=
    Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioi)
  filter_upwards [h.leftDensity, h1, h2] with p hp hc ht
  have : (𝓝[<] p.2.toNNReal).NeBot :=
    nhdsLT_neBot_of_exists_lt ⟨0, Real.toNNReal_pos.mpr ht⟩
  have e : Function.leftLim (fun t => scaledX r X t p.1) p.2.toNNReal =
      r • Function.leftLim (fun t => X t p.1) p.2.toNNReal :=
    leftLim_eq_of_tendsto (f := fun t => r • X t p.1)
      ((hc.tendsto_nhdsLT_leftLim p.2.toNNReal).const_smul r)
  rw [e, FiniteMeasure.toMeasure_smul, hp]
  exact (density_scale r _).symm

end Unified.Local18
