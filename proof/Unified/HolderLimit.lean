import Unified.HolderTrace
import Unified.RegularCoupling

/-! Removing stopping events along a diagonal sequence of heat lags.
Eventual coverage suffices without monotonicity. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Regular
open HeatStart Shift Shift.Endpoint

private theorem diagonal_limit {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {q : ℝ} {E : ℕ → Set Ω} (he : ∀ n, MeasurableSet (E n))
    (hc : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ω ∈ E n) {K : ℝ≥0∞}
    {f : ℕ → Ω → ℝ} {g : Ω → ℝ} (hm : ∀ n, Measurable (f n))
    (ht : ∀ᵐ ω ∂Q, Tendsto (fun n => f n ω) atTop (𝓝 (g ω)))
    (hb : ∀ n, (∫⁻ ω in E n, ENNReal.ofReal |f n ω| ^ q ∂Q) ≤ K) :
    (∫⁻ ω, ENNReal.ofReal |g ω| ^ q ∂Q) ≤ K := by
  let U (n : ℕ) := (E n).indicator (fun ω => ENNReal.ofReal |f n ω| ^ q)
  have hu (n : ℕ) : Measurable (U n) :=
    ((continuous_abs.measurable.comp (hm n)).ennreal_ofReal.pow_const q).indicator (he n)
  refine (lintegral_mono_ae ?_).trans ((lintegral_liminf_le (u:=atTop) hu).trans ?_)
  · filter_upwards [hc,ht] with ω hw hlim
    have hl : Tendsto (fun n => U n ω) atTop (𝓝 (ENNReal.ofReal |g ω| ^ q)) := by
      refine (((ENNReal.continuous_ofReal.tendsto _).comp hlim.abs).ennrpow_const q).congr' ?_
      filter_upwards [hw] with n hn
      simp [U,hn]
    exact hl.liminf_eq.ge
  refine liminf_le_of_frequently_le ?_
  exact (Eventually.of_forall fun n => by
    unfold U
    rw [lintegral_indicator (he n)]
    exact hb n).frequently

theorem remove_stops {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {Y : Ω → FiniteMeasure ℝ} (hm : Measurable Y)
    (hr : ∀ᵐ ω ∂Q, (Y ω : Measure ℝ) = Paths.densityMeasure (recoveredProfile (Y ω)))
    {q H : ℝ} (_hq : 0 < q) {E : ℕ → Set Ω} (he : ∀ n, MeasurableSet (E n))
    (hc : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ω ∈ E n) {K : ℝ≥0∞}
    (hv : ∀ n, ∀ ε ∈ Ioc (0:ℝ) 1,
      (∫⁻ ω in E n, ENNReal.ofReal |evolve (Y ω) ε 0| ^ q ∂Q) ≤ K)
    (hi : ∀ n, ∀ x z ε : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 → ε ∈ Ioc (0:ℝ) 1 →
      (∫⁻ ω in E n, ENNReal.ofReal |(evolve (Y ω) ε x - evolve (Y ω) ε z) / |x-z|^H| ^ q ∂Q) ≤ K) :
    (∫⁻ ω, (recoveredProfile (Y ω) 0 : ℝ≥0∞) ^ q ∂Q) ≤ K ∧
      ∀ x z : ℝ, |x-z| ∈ Ioc (0:ℝ) 1 →
      (∫⁻ ω, ENNReal.ofReal |((recoveredProfile (Y ω) x : ℝ) -
        recoveredProfile (Y ω) z) / |x-z|^H| ^ q ∂Q) ≤ K := by
  -- Fatou works for arbitrary real powers of extended nonnegative values.
  have hm' (n : ℕ) (x : ℝ) := measurable_evolve hm (lag_mem n).1 x
  constructor
  · have hu := diagonal_limit (q:=q) (K:=K) (g:=fun ω => (recoveredProfile (Y ω) 0 : ℝ))
      he hc (fun n => hm' n 0)
      (hr.mono fun ω hω => heat_trace (recoveredProfile _).continuous hω 0)
      (fun n => hv n _ (lag_mem n))
    simpa only [abs_of_nonneg (NNReal.coe_nonneg _),ENNReal.ofReal_coe_nnreal] using hu
  intro x z hx
  refine diagonal_limit he hc (fun n => ((hm' n x).sub (hm' n z)).div_const (|x-z|^H))
    ?_ (fun n => hi n x z _ hx (lag_mem n))
  filter_upwards [hr] with ω hw
  have ht := heat_trace (recoveredProfile _).continuous hw
  exact ((ht x).sub (ht z)).div_const _

end Unified.Regular
