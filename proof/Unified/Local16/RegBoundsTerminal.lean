import Unified.Local16.RegBoundsMass
import Unified.Local16.RegBoundsTrue
open MeasureTheory ProbabilityTheory Filter Set Topology Unified SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction Unified.Conv
noncomputable section
namespace RegularizedBounds
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {u b : Paths.Field Ω} {a γ : ℝ} {T : ℝ≥0}
  {α : Stable.Index}

open SHEClosed.Actual (white_local)
variable [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {D : Stable.MarkedPRM α P F}

open Unified.Mild Unified.Gaussian Unified.HeatStart
variable {s : ℝ≥0}

theorem white_budget (data : Paths.WeakData P F 2 μ X u)
    (h : Gaussian.RootInput W 1 μ X b) (T : ℝ≥0) :
    Local16.ClockRoot.MassBudget P T μ u := by
  obtain ⟨p,l,_,he⟩ := white_identity data h
  exact mass_budget data.adapted data.cadlag data.leftDensity data.predictable
    (white_pre p l he) T

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem jump_fin (h : Stable.RootInput D 1 μ X b) :
    ∀ᵐ ω ∂P, ∀ t, clock α.val b ω t ≠ ∞ := by
  filter_upwards [h.global_clock] with ω hw t
  simpa only [clock,Local16.ClockRoot.accrued,mul_one] using (hw t).ne

theorem jump_budget (data : Paths.WeakData P F α.val μ X u)
    (h : Stable.RootInput D 1 μ X b) (T : ℝ≥0) :
    Local16.ClockRoot.MassBudget P T μ u := by
  obtain ⟨I,hi,_,_,he⟩ := jump_identity data h
  exact mass_budget data.adapted data.cadlag data.leftDensity data.predictable
    (jump_pre h.predictable (jump_fin h) hi he) T

theorem white_mass (data : Paths.WeakData P F 2 μ X u)
    (h : Gaussian.RootInput W 1 μ X b) (hm : RootMoment P 2 b) :
    Martingale (mass X) F P := by
  obtain ⟨p,l,_,he⟩ := white_identity data h
  exact mass_true data.adapted
    (white_true W h.predictable (B := 1) (fun _ => by simp) hm p l) he

theorem jump_mass (data : Paths.WeakData P F α.val μ X u)
    (h : Stable.RootInput D 1 μ X b) (hm : RootMoment P α.val b) :
    Martingale (mass X) F P := by
  obtain ⟨I,hi,_,_,he⟩ := jump_identity data h
  exact mass_true data.adapted
    (jump_true h.predictable (B := 1) (fun _ => by simp) hm hi) he

theorem one_heat (t x : ℝ) : heat (1 : ℝ →ᵇ ℝ) t x = 1 := by
  simp [Mild.heat]

theorem one_pair (ν : FiniteMeasure ℝ) : pair ν (1 : ℝ →ᵇ ℝ) = (ν.mass : ℝ) := by
  simp [pair,measureReal_def,← FiniteMeasure.ennreal_mass]

theorem pair_heat_one (ν : FiniteMeasure ℝ) (t : ℝ) :
    pair ν (heat (1 : ℝ →ᵇ ℝ) t) = (ν.mass : ℝ) := by
  simp only [pair,one_heat,integral_const,smul_eq_mul,mul_one,measureReal_def,
    ← FiniteMeasure.ennreal_mass,ENNReal.coe_toReal]

def WhiteTerminal (W : WhiteNoise P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (b : Paths.Field Ω) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∀ f : ℝ →ᵇ ℝ, f = 1 ∨ IsTest f →
    ∃ (p : PredictableField F (integrand 1 b (backward T T f)))
      (l : LocallySquareIntegrable P (integrand 1 b (backward T T f))),
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) + Real.sqrt 2 * localIntegral W p l T ω

def JumpTerminal (D : Stable.MarkedPRM α P F) (μ : FiniteMeasure ℝ) (X : Paths.Process Ω)
    (b : Paths.Field Ω) : Prop :=
  ∀ T : ℝ≥0, 0 < T → ∀ f : ℝ →ᵇ ℝ, f = 1 ∨ IsTest f →
    ∃ I, Stable.Compensated D (Stable.timeMarkField 1 b (backward T T f)) I ∧
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) + I T ω

theorem white_terminal (data : Paths.WeakData P F 2 μ X u)
    (g : Gaussian.RootInput W 1 μ X b) : WhiteTerminal W μ X b := by
  intro T _ f hf
  rcases hf with rfl|hf
  · have hg := backward_good T T (1 : ℝ →ᵇ ℝ)
    have p := predictable_integrand g.predictable 1 hg.1
    have l := g.testLocal hg
    obtain ⟨q,k,_,he⟩ := white_identity data g
    have hw := white_local W q p k l (isStoppingTime_const F T)
      (fun r ω x hr ht => by
        have hmem : r ∈ Ioc 0 T := ⟨hr,WithTop.coe_le_coe.mp ht⟩
        simp [integrand,backward,onTime,hmem,one_heat]) T
    refine ⟨p,l,?_⟩
    filter_upwards [he,hw] with ω hm hw'
    rw [one_pair,pair_heat_one,hm T,hw' le_rfl]
  · have hi := hf.1.continuous.integrable_of_hasCompactSupport (μ:=volume) hf.2
    obtain ⟨J,op,hJ⟩ := g.operator T
    obtain ⟨p,l,he⟩ := hJ _ (backward_good T T f)
    refine ⟨p,l,?_⟩
    filter_upwards [op.terminal data.cadlag data.initial f hi,he] with ω hx hI
    rw [hx,hI]

theorem jump_terminal (data : Paths.WeakData P F α.val μ X u)
    (g : Stable.RootInput D 1 μ X b) : JumpTerminal D μ X b := by
  intro T _ f hf
  rcases hf with rfl|hf
  · obtain ⟨I,hi,_,_,he⟩ := jump_identity data g
    have hc := jump_clip g.predictable (isStoppingTime_const F T)
      (by
        filter_upwards [jump_fin g] with ω hw t
        rw [clip_clock _ _ (zero_lt_one.trans α.property.1)]
        exact (hw _).lt_top) hi
    have hg := backward_good T T (1 : ℝ →ᵇ ℝ)
    refine ⟨_,hc.congr_field (Stable.timeMarkField_predictable g.predictable 1 hg.1) ?_,?_⟩
    · have hz : ∀ᵐ q ∂Stable.intensity α, q.1 ≠ 0 := by
        rw [ae_iff]
        simpa only [not_not] using Stable.time_fibre_null α 0
      filter_upwards [Measure.quasiMeasurePreserving_snd.ae hz] with z h0
      have hpos := pos_iff_ne_zero.mpr h0
      by_cases ht : z.2.1 ≤ T <;>
        simp [Stable.timeMarkField,clip,backward,onTime,ht,hpos,one_heat]
    · filter_upwards [he] with ω hm
      rw [one_pair,pair_heat_one,hm T,min_self]
  · have hi := hf.1.continuous.integrable_of_hasCompactSupport (μ:=volume) hf.2
    obtain ⟨J,op,hJ⟩ := g.operator T
    obtain ⟨I,hI,he⟩ := hJ _ (backward_good T T f)
    refine ⟨I,hI,?_⟩
    filter_upwards [op.terminal data.cadlag data.initial f hi,he] with ω hx hk
    rw [hx,hk]

end RegularizedBounds
