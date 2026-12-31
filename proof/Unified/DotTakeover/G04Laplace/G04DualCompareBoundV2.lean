import Unified.DotTakeover.G04FrozenR24
import Mathlib.MeasureTheory.Measure.GiryMonad

open MeasureTheory Set Filter Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section

namespace G04.Dual.CompareBound

/-- The heat density in the dual survival bound has the original
function's uniform upper bound, including the zero horizon. -/
theorem heatOn_le (f : ℝ →ᵇ ℝ) (T : ℝ≥0) (x : ℝ) :
    heatOn f T x ≤ ‖f‖ := by
  have hb (y : ℝ) : f y ≤ ‖f‖ :=
    (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm y)
  by_cases hT : T = 0
  · simpa [heatOn,hT] using hb x
  have ht : 0 < (T : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hT)
  have hk := SheTheorem.integrable_heatKernel_sub ht x
  have hi := hk.mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ f.norm_coe_le_norm)
  rw [heatOn, ite_eq_right hT]
  calc
    _ ≤ ∫ y, SheTheorem.heatKernel T (x-y) * ‖f‖ :=
      integral_mono hi (hk.mul_const _) (fun y =>
        mul_le_mul_of_nonneg_left (hb y) (SheTheorem.heatKernel_nonneg _ _))
    _ = ‖f‖ := by
      rw [integral_mul_const, SheTheorem.integral_heatKernel_sub ht x, one_mul]

theorem heat_density_le (f : ℝ →ᵇ ℝ) (T : ℝ≥0) :
    volume.withDensity (fun x => ENNReal.ofReal (heatOn f T x)) ≤
      ENNReal.ofReal ‖f‖ • (volume : Measure ℝ) := by
  rw [← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (heatOn_le f T x))

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0}
  {T : ℝ≥0}

def aliveSet (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) : Set Ω :=
    {ω | (T : WithTop ℝ≥0) < σ ω}

def aliveMeasure (P : Measure Ω) (X : Paths.Process Ω) (σ : Ω → WithTop ℝ≥0) (T : ℝ≥0) :
    Measure ℝ :=
    (P.restrict (aliveSet σ T)).bind (fun ω => (X T ω).toMeasure)

theorem alive_measurableSet (hs : IsStoppingTime F σ) :
    MeasurableSet (aliveSet σ T) := by
  change MeasurableSet {ω | (T : WithTop ℝ≥0) < σ ω}
  simpa only [Set.compl_ofPred, not_le] using (F.le T _ (hs T)).compl

theorem terminal_measurable (ha : Adapted F X) :
    Measurable (fun ω => (X T ω).toMeasure) :=
  measurable_subtypeVal.comp ((ha T).mono (F.le T) le_rfl)

/-- Extend the exact Borel-set mean domination to a bound on the actual
random measure averaged over the survival event; no density assumption
at the endpoint and no independence assumption are needed here. -/
theorem alive_measure_le {f : ℝ → ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {J : Ω → List Hit} {α γ ε L B : ℝ} {b : Branch}
    (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T) :
    aliveMeasure P X σ T ≤ volume.withDensity (fun x => ENNReal.ofReal (heatOn f T x)) := by
  have hs := alive_measurableSet h.stopped.stopping (T:=T)
  have hm := terminal_measurable h.stopped.adapted (T:=T)
  apply Measure.le_iff.mpr
  intro A hA
  obtain ⟨hi, hle⟩ := h.alive A hA
  have hnon (ω : Ω) : 0 ≤ survive X σ T A ω := by
    unfold survive
    exact indicator_nonneg (fun _ _ => measureReal_nonneg) _
  have eq :
      (aliveSet σ T).indicator (fun ω => (X T ω).toMeasure A) =
        fun ω => ENNReal.ofReal (survive X σ T A ω) := by
    funext ω
    by_cases hω : ω ∈ aliveSet σ T
    · have hω' : ω ∈ {ω | (T:WithTop ℝ≥0) < σ ω} := hω
      rw [indicator_of_mem hω, survive, indicator_of_mem hω',
        Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    · have hω' : ω ∉ {ω | (T:WithTop ℝ≥0) < σ ω} := hω
      rw [indicator_of_notMem hω, survive, indicator_of_notMem hω',
        ENNReal.ofReal_zero]
  rw [aliveMeasure, Measure.bind_apply hA hm.aemeasurable,
    ← lintegral_indicator hs, eq, ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hnon)]
  exact (ENNReal.ofReal_le_ofReal hle).trans ENNReal.ofReal_toReal_le

theorem alive_lintegral_bound {f : ℝ →ᵇ ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {J : Ω → List Hit} {α γ ε L B : ℝ} {b : Branch}
    (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    (g : ℝ → ℝ≥0∞) (hg : Measurable g) :
    (∫⁻ ω, ∫⁻ x, g x ∂(X T ω).toMeasure ∂P.restrict (aliveSet σ T)) ≤
      ENNReal.ofReal ‖f‖ * ∫⁻ x, g x := by
  have hm := terminal_measurable h.stopped.adapted (T:=T)
  rw [← Measure.lintegral_bind hm.aemeasurable hg.aemeasurable]
  have hle := (alive_measure_le h).trans (heat_density_le f T)
  exact (lintegral_mono' hle le_rfl).trans_eq (by rw [lintegral_smul_measure,smul_eq_mul])

/-- The forward random test can vary with its own outcome on the original
forward space. Dual averaging uses only the independent product law.
The right integral is the expected L1/TV difference when g is its density
absolute difference. -/
theorem product_alive_lintegral_bound {S : Type*} [MeasurableSpace S] {Q : Measure S}
    {f : ℝ →ᵇ ℝ} {μ : FiniteMeasure ℝ}
    {v : Paths.Field Ω} {J : Ω → List Hit} {α γ ε L B : ℝ} {b : Branch}
    (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    (g : S → ℝ → ℝ≥0∞) (hg : Measurable (Function.uncurry g)) :
    (∫⁻ ξ, ∫⁻ ω, ∫⁻ x, g ξ x ∂(X T ω).toMeasure ∂P.restrict (aliveSet σ T) ∂Q) ≤
      ENNReal.ofReal ‖f‖ * (∫⁻ ξ, ∫⁻ x, g ξ x ∂volume ∂Q) := by
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply lintegral_mono
  intro ξ
  exact alive_lintegral_bound h (g ξ) (hg.comp measurable_prodMk_left)

theorem exp_neg_lipschitz_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.exp (-x) - Real.exp (-y)| ≤ |x-y| := by
  wlog h : x ≤ y generalizing x y
  · rw [abs_sub_comm (Real.exp (-x)), abs_sub_comm x]
    exact this hy hx (le_of_not_ge h)
  have hn : 0 ≤ 1 - Real.exp (x-y) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (sub_nonpos.mpr h))
  have he : 1 - Real.exp (x-y) ≤ y-x := by
    linarith [Real.add_one_le_exp (x-y)]
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg h))),
    abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
  calc
    _ = Real.exp (-x) * (1 - Real.exp (x-y)) := by
      rw [mul_sub, mul_one, ← Real.exp_add]
      congr 2; ring
    _ ≤ 1 * (1 - Real.exp (x-y)) :=
      mul_le_mul_of_nonneg_right (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)) hn
    _ ≤ y-x := by simpa using he

/-- The cutoff error coefficient is nonnegative for the original range.
The full interior diagonal identity is intentionally not asserted here. -/
theorem gapConst_nonneg (b : Branch) {q : ℝ} (hq : b.index < q) :
    0 ≤ b.gapConst q := by
  cases b with
  | linear => simp [Branch.gapConst]
  | stable a =>
    exact div_nonneg (Stable.coefficient_pos a).le (sub_nonneg.mpr hq.le)

#print axioms heatOn_le
#print axioms heat_density_le
#print axioms alive_measurableSet
#print axioms terminal_measurable
#print axioms alive_measure_le
#print axioms alive_lintegral_bound
#print axioms product_alive_lintegral_bound
#print axioms exp_neg_lipschitz_nonneg
#print axioms gapConst_nonneg

end G04.Dual.CompareBound
