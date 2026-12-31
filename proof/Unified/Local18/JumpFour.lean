import Unified.Local18.JumpPin
import Mathlib.MeasureTheory.Measure.Sub

/-! r2354 nonnegative-heat-jumps. The event works simultaneously for all
positive jump times, all target times and all centres. For the two shifted
coefficients the input uses the actual weak equation with exponent one
applied to the predictable amplitude, not to the original density. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18.Jumps
local notation "FM" => FiniteMeasure ℝ
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}
    {t s T : ℝ≥0} {Y : Clock.Trajectory}

open Pin Gaussian
variable {γ ξ : ℝ} {A : Set ℝ} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}

def PositiveJump (Y : Clock.Trajectory) : Prop :=
  ∀ s : ℝ≥0, 0 < s → ∃ Δ : FM,
    Δ.toMeasure + (Function.leftLim Y s).toMeasure = (Y s).toMeasure

theorem positive_jump (h : StateOrder Y) : PositiveJump Y := by
  intro s hs
  exact ⟨⟨(Y s).toMeasure - (Function.leftLim Y s).toMeasure,inferInstance⟩,
    Measure.sub_add_cancel_of_le (h s hs)⟩

/-- The same measure increment represents the jumps of all backward heat
probes. The terminal time itself is excluded. -/
theorem backward_increment (hy : IsCadlag Y) (hp : PositiveJump Y)
    (hs : 0 < s) : ∃ Δ : FM,
    Δ.toMeasure + (Function.leftLim Y s).toMeasure = (Y s).toMeasure ∧
    ∀ R : ℝ, (s:ℝ) < R → ∀ x : ℝ,
      backward Y R x s - Function.leftLim (backward Y R x) s = evolve Δ (R-s) x := by
  obtain ⟨Δ,he⟩ := hp s hs
  refine ⟨Δ,he,fun R hr x => ?_⟩
  rw [left_eq hy x hs hr]
  unfold backward evolve
  rw [← he, integral_add_measure (slice_integrable Δ (sub_pos.mpr hr) x)
    (slice_integrable (Function.leftLim Y s) (sub_pos.mpr hr) x),add_sub_cancel_right]

def Full (P : Measure Ω) (X : Paths.Process Ω) : Prop :=
  ∃ E : Set Ω, MeasurableSet E ∧ P Eᶜ = 0 ∧ ∀ ω ∈ E,
    Good (fun s => X s ω) ∧ PositiveJump (fun s => X s ω)

omit [IsProbabilityMeasure P] in
theorem full_of_ae (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hj : ∀ᵐ ω ∂P, StateOrder (fun t => X t ω)) : Full P X := by
  obtain ⟨N,sub,hm,hn⟩ := exists_measurable_superset_of_null (ae_iff.mp (hc.and hj))
  refine ⟨Nᶜ,hm.compl,by rwa [compl_compl],?_⟩
  intro ω hw
  have h : IsCadlag (fun s => X s ω) ∧ StateOrder (fun s => X s ω) :=
    Classical.byContradiction fun e => hw (sub e)
  exact ⟨good h.1 h.2,positive_jump h.2⟩

omit [IsProbabilityMeasure P] in
theorem of_continuity (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (h : ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) : Full P X :=
  full_of_ae hc (h.mono fun _ hw => continuous_order hw)

/-- Independent of the coefficient exponent and of any deterministic bound
on the predictable field. LocalIdentity supplies the compensated integral. -/
theorem of_marked [F.IsComplete P] (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (eq : ∀ f, IsTest f → Stable.LocalIdentity D γ μ X u f) : Full P X :=
  full_of_ae hc (marked_order hc eq)

theorem of_primitive (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => X t ω))
    (hu : Paths.PredictableField F.predictable u)
    (eq : ∀ f, IsTest f → Stable.WeakIdentity D γ μ X u f) : Full P X :=
  full_of_ae hc ((jump_heat_jumps_of_equation hc (testLaw_of_weak hu eq)).mono
    fun _ hw => state_order hw)

theorem primitive_weak (h : PrimitiveWeak D γ μ X u) : Full P X :=
  of_primitive h.paths.cadlag h.paths.predictable h.equation

theorem primitive_solution (h : Stable.Solution D γ μ X u) : Full P X :=
  of_primitive h.paths.cadlag h.paths.predictable h.equation

theorem stable_weak [F.IsComplete P] (h : StableWeak D γ μ X u) : Full P X :=
  of_marked h.paths.cadlag h.equation

theorem marked_path [F.IsComplete P] {b : Scheme δ.val} (h : MarkedPath D b γ μ X u) :
    Full P X :=
  of_marked h.data.cadlag h.equation

theorem marked_power [F.IsComplete P] (h : MarkedPath D .power γ μ X u) : Full P X :=
  marked_path h

theorem marked_shift [F.IsComplete P] (hξ : 0 < ξ) (hi : OrdConnected A)
    (hb : Bornology.IsBounded A)
    (h : MarkedPath D (.regularized ξ hξ A hi (fun _ => hb)
      (fun he => (δ.property.2.ne he).elim)) γ μ X u) : Full P X :=
  marked_path h

theorem stable_solution [F.IsComplete P] (h : Stable.LocalSolution D γ μ X u) : Full P X :=
  full_of_ae h.paths.cadlag ((jump_heat_jumps h).mono fun _ hw => state_order hw)

variable [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}

theorem gaussian_weak (h : GaussianWeak W γ μ X u) : Full P X :=
  of_continuity h.paths.cadlag (h.paths.gaussian rfl)

theorem white_path {b : Scheme 2} (h : WhitePath W b γ μ X u) : Full P X :=
  of_continuity h.data.cadlag (h.data.gaussian rfl)

theorem white_power (h : WhitePath W .power γ μ X u) : Full P X :=
  white_path h

theorem white_shift (hξ : 0 < ξ)
    (h : WhitePath W (.regularized ξ hξ univ ordConnected_univ
      (fun he => (lt_irrefl _ he).elim) (fun _ => rfl)) γ μ X u) : Full P X :=
  white_path h

theorem gaussian_solution (h : Gaussian.Solution W γ μ X u) : Full P X :=
  full_of_ae h.paths.cadlag ((white_heat_jumps h).mono fun _ hw => state_order hw)

end Unified.Local18.Jumps
