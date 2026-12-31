import Unified.Local18.DriverZero
import Unified.BridgeEquality

/-! The state at the finite stopping time is read in the stopped
sigma-algebra. Restriction to the zero event needs no normalization.
A countable dense family of mass reads yields one event for all lags,
for this particular stopping time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α γ : ℝ} {ξ : Ω → FM} {μ : FM} {τ : Ω → ℝ≥0}

omit [IsProbabilityMeasure P] [F.IsComplete P] in
theorem measurable_zero_state {Z : Ω → FM} (h : Measurable Z) :
    MeasurableSet {ω | Z ω = 0} := by
  let : MeasurableEq FM := measurable_state_eq
  exact measurableSet_eq_fun h measurable_const

omit [IsProbabilityMeasure P] in
theorem zero_past (h : RandomPaths P F α ξ X u)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    MeasurableSet[hτ.measurableSpace] {ω | X (τ ω) ω = 0} :=
  @measurable_zero_state Ω hτ.measurableSpace _ (read_stopping hτ h.adapted h.cadlag)

theorem zero_lag_event {K : Kernel FM FM} {t : ℝ≥0} (tr : Transition P F X t K)
    (h : RandomPaths P F α ξ X u) (zero : K 0 = Measure.dirac 0)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    P {ω | X (τ ω) ω = 0 ∧ X (τ ω+t) ω ≠ 0} = 0 := by
  let B := {ω | X (τ ω) ω = 0}
  let A := {η : FM | η = 0}
  have mb := zero_past h hτ
  have ma : MeasurableSet A := measurable_zero_state measurable_id
  change P (B ∩ (path τ X t) ⁻¹' Aᶜ) = 0
  rw [tr.event hτ h mb ma.compl]
  refine (lintegral_congr_ae (g := fun _ => (0:ℝ≥0∞)) ?_).trans (by simp)
  filter_upwards [ae_restrict_mem (hτ.measurableSpace_le _ mb)] with ω hw
  have hz : state τ X ω = 0 := hw
  rw [hz,zero,Measure.dirac_apply' _ ma.compl]
  simp [A]

theorem zero_fixed_lag {K : Kernel FM FM} {t : ℝ≥0} (tr : Transition P F X t K)
    (h : RandomPaths P F α ξ X u) (zero : K 0 = Measure.dirac 0)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → X (τ ω+t) ω = 0 := by
  rw [ae_iff]
  simpa only [not_forall,exists_prop] using zero_lag_event tr h zero hτ

omit [IsProbabilityMeasure P] [F.IsComplete P] in
theorem zero_all_lags_of_fixed (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (mb : MeasurableSet {ω | X (τ ω) ω = 0})
    (he : ∀ t : ℝ≥0, ∀ᵐ ω ∂P, X (τ ω) ω = 0 → X (τ ω+t) ω = 0) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → ∀ t : ℝ≥0, X (τ ω+t) ω = 0 := by
  let Q := P.restrict {ω | X (τ ω) ω = 0}
  let I := fun (t : ℝ≥0) (ω : Ω) => ((X (τ ω+t) ω).mass : ℝ)
  have hi : ∀ᵐ ω ∂Q, IsCadlag (fun t => I t ω) := by
    filter_upwards [ae_restrict_of_ae hc] with ω hw
    exact (cadlag_shift hw (τ ω)).continuous_comp
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass)
  have eq (t : ℝ≥0) : I t =ᵐ[Q] fun _ => (0:ℝ) := by
    filter_upwards [ae_restrict_mem mb,ae_restrict_of_ae (he t)] with ω hω h
    simp only [I,h hω,FiniteMeasure.zero_mass,NNReal.coe_zero]
  have all := Stable.cadlag_indistinguishable (J := fun _ _ => (0:ℝ)) hi
    (ae_of_all _ fun _ => IsCadlag.const) eq
  apply (ae_restrict_iff' mb).mp
  filter_upwards [all] with ω hw t
  exact (FiniteMeasure.mass_zero_iff _).mp (NNReal.coe_eq_zero.mp (hw t))

theorem zero_all_lags {K : ℝ≥0 → Kernel FM FM} (tr : ∀ t, Transition P F X t (K t))
    (h : RandomPaths P F α ξ X u) (zero : ∀ t, K t 0 = Measure.dirac 0)
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) :
    ∀ᵐ ω ∂P, X (τ ω) ω = 0 → ∀ t : ℝ≥0, X (τ ω+t) ω = 0 :=
  zero_all_lags_of_fixed h.cadlag (hτ.measurableSpace_le _ (zero_past h hτ))
    (fun t => zero_fixed_lag (tr t) h (zero t) hτ)

end Unified.Local18
