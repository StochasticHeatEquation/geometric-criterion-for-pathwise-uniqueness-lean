import KilledRegular45
import Unified.Local16.Peak

/-! The q = 1 maximal estimate for the actual integrals and the
terminal-one pairings. The bound uses the free coefficient clock
and the integrable start only. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open Unified.Stable (Index MarkedPRM Compensated)
open RegularizedBounds (mass)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {T t s : ℝ≥0} {A : Calendar45} {R : Noise45 Ω}
    {X : ℝ≥0 → Ω → FiniteMeasure ℝ} {ξ : Ω → FiniteMeasure ℝ}
    {a : Index} {D : MarkedPRM a P F} {W : WhiteNoise P F}
    {c u v : ℝ≥0 → Ω → ℝ → ℝ} {f : ℝ≥0 × ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ}

open Tail (peak size)

/-- The bound on the extended nonnegative integral refers to the
actual supremum. Its real value is also integrable. -/
def Peak45 (P : Measure Ω) (J : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) :=
  (∫⁻ ω, peak (size J) t ω ∂P) < ∞ ∧
    Integrable (fun ω => (peak (size J) t ω).toReal) P ∧
    ∀ᵐ ω ∂P, ∀ s ≤ t, ‖J s ω‖ ≤ (peak (size J) t ω).toReal

omit [IsProbabilityMeasure P] in
theorem peak45 [F.IsComplete P] (h : Adapted F J)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => J s ω))
    (hp : (∫⁻ ω, peak (size J) t ω ∂P) < ∞) : Peak45 P J t := by
  classical
  let K := fun s ω => if IsCadlag (fun r => J r ω) then J s ω else 0
  have eq : ∀ᵐ ω ∂P, ∀ s, K s ω = J s ω := hc.mono fun ω hw s => ite_eq_left hw
  have ha : Adapted F K := by
    intro s S hS
    refine Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (h s hS) ?_
    filter_upwards [eq] with ω he
    simp only [mem_preimage,he]
  have hk (ω : Ω) : IsCadlag (fun s => K s ω) := by
    by_cases e : IsCadlag (fun s => J s ω)
    · simpa only [K,ite_eq_left e] using e
    simp only [K,ite_eq_right e]
    exact IsCadlag.const
  have hm : AEMeasurable (peak (size J) t) P := by
    refine (Tail.peak_meas_cadlag ha hk t).aemeasurable.congr ?_
    filter_upwards [eq] with ω he
    simp only [peak,size,he]
  refine ⟨hp,integrable_toReal_of_lintegral_ne_top hm hp.ne,?_⟩
  filter_upwards [ae_lt_top' hm hp.ne] with ω hw
  intro s hs
  have eb : ‖J s ω‖ₑ ≤ peak (size J) t ω :=
    le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  simpa using ENNReal.toReal_mono hw.ne eb

variable [F.IsComplete P]

theorem stable_sup45 (ht : t ≤ T) (hf : ∀ p, ‖f p‖ ≤ 1) (ho : Ordered45 P T u v)
    (hr : Root45 P a.val T c v) (hj : stable45 D (integrand45 t c u f) J) (r : ℝ≥0) :
    (∫⁻ ω, peak (size J) r ω ∂P) < ∞ :=
  Local16.root_peak (H := fun ω s y => integrand45 t c u f s ω y) (D := D) hj r
    (root_bound45 (zero_lt_one.trans a.property.1) ht hf ho hr r)

variable [F.IsRightContinuous]

theorem white_sup45 (ht : t ≤ T) (hf : ∀ p, ‖f p‖ ≤ 1) (ho : Ordered45 P T u v)
    (hr : Root45 P 2 T c v) (hj : WhiteRead45 W (integrand45 t c u f) J) (r : ℝ≥0) :
    (∫⁻ ω, peak (size J) r ω ∂P) < ∞ := by
  let H := integrand45 t c u f
  obtain ⟨p,l,rfl⟩ := hj
  let M := fun s ω => Real.sqrt 2 * localIntegral W p l s ω
  obtain ⟨hi,hz,had,_,_⟩ := localIntegral_spec W p l
  have ad : Adapted F M := by
    intro q
    let : MeasurableSpace Ω := F q
    exact measurable_const.mul (had q).measurable
  have hc (ω) : Continuous (fun s => M s ω) := continuous_const.mul (hi.1 ω)
  have h0 : M 0 = 0 := by funext ω; simp [M,hz]
  have sqb : Tail.SquareBound P F M (pathEnergy H) := by
    intro A B ha hb hab q hq'
    simpa only [M,← ofReal_norm,← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs,
      sq_abs] using Gaussian.stopped_energy_le W p l ha hb hab q hq'
  have hmax := Tail.gaussian_max sqb hc h0
    (by intro s; let : MeasurableSpace Ω := F s; exact (ad s).eNorm)
    p.measurable_pathEnergy (pathEnergy_mono H)
    (Tail.clock_cap_of_integral (spatialEnergy H)) r le_rfl
  simp only [ENNReal.rpow_one] at hmax
  refine hmax.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have hb := root_bound45 (by norm_num : (0:ℝ)<2) ht hf ho hr r
  simpa only [cost_real45,← Tail.scalar_energy,Tail.energy,Tail.clock,ENNReal.rpow_two,H,
    NNReal.coe_zero] using hb

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem Terminal45.peak45 (g : Terminal45 P F ξ X t f J)
    (hm : Measurable f) (hn : ∀ p, 0 ≤ f p) (hb : ∀ p, ‖f p‖ ≤ 1)
    (hx : Measurable[F 0] ξ) (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P)
    (hp : (∫⁻ ω, peak (size J) t ω ∂P) < ∞) :
    Peak45 P (plus45 ξ f J) t := by
  have ha : Integrable (startRead ξ f) P := by
    refine hi.mono' ((start_meas 0 hx hm).mono (F.le 0) le_rfl).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [startRead,Real.norm_of_nonneg (pair_bounds45 hn hb 0 (ξ ω)).1]
    exact (pair_bounds45 hn hb 0 (ξ ω)).2
  refine Window.peak45 (F := F) (fun s => (g.mart.stronglyMeasurable s).measurable)
    g.cadlag ?_
  calc
    _ ≤ ∫⁻ ω, ‖startRead ξ f ω‖ₑ + peak (size J) t ω ∂P := by
      refine lintegral_mono fun ω => iSup_le fun s => iSup_le fun hs => ?_
      exact (eNorm_add_le _ _).trans (add_le_add le_rfl
        (le_iSup_of_le s (le_iSup_of_le hs le_rfl)))
    _ < ∞ := by
      rw [lintegral_add_left' ha.aestronglyMeasurable.eNorm]
      exact ENNReal.add_lt_top.mpr ⟨ha.hasFiniteIntegral,hp⟩

end Unified.Theory10.Window
