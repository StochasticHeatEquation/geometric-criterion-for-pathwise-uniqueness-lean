import Unified.Local16.RegBoundsTerminal
open MeasureTheory ProbabilityTheory Filter Set Topology Unified SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
noncomputable section
namespace RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {u b : Paths.Field Ω} {a γ : ℝ} {T : ℝ≥0}
  {α : Stable.Index}

open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Conditional (Scheme)
open Unified.Local16
variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {D : Stable.MarkedPRM α P F}

open Unified.Mild Unified.Gaussian Unified.HeatStart
variable {B : ℝ≥0} {e : Scheme a} {L : ClockRoot.Driver P F a}

/-- Group 26's constant depends only on horizon, exponents and the mass
bound. The two stochastic drivers use this same function of four variables. -/
def physicalNorm (u : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  eLpNorm (ClockRoot.realField u ω) 2 (volume.restrict (strip T))

def physicalRoot (a : ℝ) (b : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :=
  (∫⁻ z in strip T, value b ω z ^ a) ^ (1/a:ℝ)

omit m in
theorem physical_root_eq (a : ℝ) (b : Paths.Field Ω) (T : ℝ≥0) (ω : Ω) :
    physicalRoot a b T ω = root a b T ω := by
  rw [physicalRoot,← window]
  rfl

/-- All windows simultaneously, with the open time convention of the paper. -/
structure Energy (P : Measure Ω) (a γ : ℝ) (u b : Paths.Field Ω) (B : ℝ≥0) : Prop where
  paths : ∀ᵐ ω ∂P, ∀ T : ℝ≥0, (∫⁻ z in strip T, value b ω z ^ a) < ∞ ∧
    MemLp (ClockRoot.realField u ω) 2 (volume.restrict (strip T)) ∧
    IntegrableOn (ClockRoot.realField u ω) (strip T)
  finite : ∀ T, ClockRoot.constant T a γ B ≠ ∞
  bound : ∀ T, (∫⁻ ω, physicalNorm u T ω ∂P) + (∫⁻ ω, physicalRoot a b T ω ∂P) ≤
    ClockRoot.constant T a γ B

theorem energy (ha : RootAux.Admissible a γ) (hB : μ.mass ≤ B)
    (q : L.Equation e γ μ X u) (hl : ∀ t, ClockRoot.MassBudget P t μ u) :
    Energy P a γ u (amplitude e γ u) B := by
  have hb : μ.toMeasure univ ≤ (B:ℝ≥0∞) := by
    rw [← FiniteMeasure.ennreal_mass]
    exact ENNReal.coe_le_coe.mpr hB
  have hu := (ClockRoot.original q 0).1
  have hp := amplitude_pred e γ hu
  have hw (t) (ht : 0 < t) := ClockRoot.scheme_bounds ht ha hb q (hl t)
  refine ⟨?_,fun T => ClockRoot.constant_fin ha T B,?_⟩
  · have hn (n : ℕ) := (hw (n+1) (by positivity)).2.1
    filter_upwards [ae_all_iff.mpr hn] with ω hω T
    obtain ⟨n,hn⟩ := exists_nat_gt T
    have ht : T ≤ (n:ℝ≥0)+1 := hn.le.trans le_self_add
    obtain ⟨hc,h2,h1⟩ := hω n
    rw [ClockRoot.tail_clock hp] at hc
    have sub : strip T ⊆ strip ((n:ℝ≥0)+1) :=
      fun _ hz => ⟨⟨hz.1.1,hz.1.2.trans_le (NNReal.coe_le_coe.mpr ht)⟩,trivial⟩
    rw [window] at h2 h1
    refine ⟨?_,h2.mono_measure (Measure.restrict_mono sub le_rfl),
      memLp_one_iff_integrable.mp (h1.mono_measure (Measure.restrict_mono sub le_rfl))⟩
    rw [← window]
    exact (ClockRoot.accrued_mono a (amplitude e γ u) ω ht).trans_lt hc
  · intro T
    rcases eq_or_lt_of_le (show 0 ≤ T from bot_le) with ht|ht
    · have hr := inv_pos.mpr (zero_lt_one.trans ha.lower)
      simp [← ht,physicalNorm,physicalRoot,strip,ClockRoot.strip,ENNReal.zero_rpow_of_pos hr]
    have h := (hw T ht).2.2
    simp_rw [ClockRoot.tail_clock hp] at h
    simp_rw [physicalNorm,physical_root_eq,← window]
    exact h

theorem white_roots {c : Scheme 2} (ha : RootAux.Admissible 2 γ)
    (q : ClockRoot.WhiteEquation W c γ μ X u)
    (hl : ∀ t, ClockRoot.MassBudget P t μ u) : RootMoment P 2 (amplitude c γ u) := by
  intro T
  have h := ClockRoot.roots (d:=.white W) (s:=c) (X:=X) ha q (fun t _ => hl t) T
  simp_rw [ClockRoot.tail_clock (amplitude_pred c γ q.choose.predictable)] at h
  exact h

theorem jump_roots {d : Scheme α.val} (ha : RootAux.Admissible α.val γ)
    (q : ClockRoot.MarkedEquation D d γ μ X u)
    (hl : ∀ t, ClockRoot.MassBudget P t μ u) : RootMoment P α.val (amplitude d γ u) := by
  intro T
  have h := ClockRoot.marked_roots ha q (fun t _ => hl t) T
  simp_rw [ClockRoot.marked_clock (amplitude_pred d γ q.choose.predictable)] at h
  exact h

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem real_moments (en : Energy P a γ u b B)
    (hu : Paths.PredictableField F.predictable u)
    (hb : Paths.PredictableField F.predictable b) (T : ℝ≥0) :
    Integrable (fun ω => (physicalNorm u T ω).toReal) P ∧
    Integrable (fun ω => (physicalRoot a b T ω).toReal) P ∧
    (∫ ω, (physicalNorm u T ω).toReal ∂P) + (∫ ω, (physicalRoot a b T ω).toReal ∂P)
      ≤ (ClockRoot.constant T a γ B).toReal := by
  have h2 : Measurable (physicalNorm u T) := by
    unfold physicalNorm
    simp_rw [← window,ClockRoot.norm_two hu]
    exact ((ClockRoot.accrued_past hu 2 T).mono (F.le T) le_rfl).pow_const (1/(2:ℝ))
  have ha : Measurable (physicalRoot a b T) := by
    rw [show physicalRoot a b T = root a b T from funext (physical_root_eq a b T)]
    exact ((ClockRoot.accrued_past hb a T).mono (F.le T) le_rfl).pow_const (1/a:ℝ)
  obtain ⟨h₁,h₂⟩ := ENNReal.add_ne_top.mp (ne_top_of_le_ne_top (en.finite T) (en.bound T))
  refine ⟨integrable_toReal_of_lintegral_ne_top h2.aemeasurable h₁,
    integrable_toReal_of_lintegral_ne_top ha.aemeasurable h₂,?_⟩
  rw [integral_toReal h2.aemeasurable (ae_lt_top h2 h₁),
    integral_toReal ha.aemeasurable (ae_lt_top ha h₂),← ENNReal.toReal_add h₁ h₂]
  exact ENNReal.toReal_mono (en.finite T) (en.bound T)

end RegularizedBounds
