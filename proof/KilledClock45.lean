import KilledStatic45
import Unified.Local16.RegBoundsTrue

open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window
open Unified.Theory07.Killing (Wiener)
open Unified.Stable (Index MarkedPRM Compensated amplitudeClock)
open RegularizedBounds (peak_true local_end)
set_option maxHeartbeats 800000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F} {W : WhiteNoise P F}
    {T t : ℝ≥0} {U : Set ℝ} {V : Window} {L : ℝ}
    {c u v : ℝ≥0 → Ω → ℝ → ℝ} {f : ℝ≥0 × ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ}

/-- Use the original space-time order in the cap-removal construction. -/
def Ordered45 (P : Measure Ω) (T : ℝ≥0) (u v : ℝ≥0 → Ω → ℝ → ℝ) :=
  ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ, 0 ≤ u z.1 ω z.2 ∧ u z.1 ω z.2 ≤ v z.1 ω z.2

def coef45 (c v : ℝ≥0 → Ω → ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  c s ω y * v s ω y

def cost45 (α : ℝ) (t : ℝ≥0) (b : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :=
  ∫⁻ s in Ioc 0 t, ∫⁻ y, ‖b s ω y‖ₑ ^ α ∂volume
    ∂((volume : Measure ℝ).comap NNReal.toReal)

def Root45 (P : Measure Ω) (α : ℝ) (T : ℝ≥0) (c v : ℝ≥0 → Ω → ℝ → ℝ) :=
  (∫⁻ ω, cost45 α T (coef45 c v) ω ^ (1/α) ∂P) < ∞

def integrand45 (t : ℝ≥0) (c u : ℝ≥0 → Ω → ℝ → ℝ)
    (f : ℝ≥0 × ℝ → ℝ) (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  if s ∈ Ioc 0 t then c s ω y * u s ω y * f (s,y) else 0

omit m in
theorem cost_real45 (α : ℝ) (t : ℝ≥0) (b : ℝ≥0 → Ω → ℝ → ℝ) (ω : Ω) :
    cost45 α t b ω = Tail.clock α 0 t b ω := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hpre : NNReal.toReal ⁻¹' Ioc (0:ℝ) (t:ℝ) = Ioc 0 t := by ext s; simp
  let g := fun s : ℝ => ∫⁻ y, ‖b s.toNNReal ω y‖ₑ ^ α
  have e : (∫⁻ s in Ioc (0:ℝ) (t:ℝ), g s) =
      ∫⁻ s in Ioc 0 t, g (s:ℝ) ∂((volume : Measure ℝ).comap NNReal.toReal) := by
    rw [← he.lintegral_map g, ← hpre, ← Measure.restrict_map he.measurable measurableSet_Ioc,
      he.map_comap, NNReal.range_coe, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (show Ioc (0:ℝ) (t:ℝ) ⊆ Ici 0 from fun _ hx => hx.1.le)]
  simpa only [cost45,Tail.clock,g,Real.toNNReal_coe,NNReal.coe_zero] using e.symm

omit [IsProbabilityMeasure P] in
theorem cost_bound45 {α : ℝ} (hα : 0 < α) (ht : t ≤ T)
    (hf : ∀ p, ‖f p‖ ≤ 1) (ho : Ordered45 P T u v)
    (c : ℝ≥0 → Ω → ℝ → ℝ) (r : ℝ≥0) :
    ∀ᵐ ω ∂P, cost45 α r (integrand45 t c u f) ω ≤ cost45 α T (coef45 c v) ω := by
  let μ := (volume : Measure ℝ).comap NNReal.toReal
  have e : box T univ = (μ.restrict (Ioc 0 T)).prod volume := by
    simpa only [box,timeSpace,μ,Measure.restrict_univ] using
      (Measure.prod_restrict (μ := μ) (ν := (volume : Measure ℝ)) (Ioc 0 T) univ).symm
  filter_upwards [ho] with ω hw
  rw [e] at hw
  have hs := Measure.ae_ae_of_ae_prod hw
  unfold cost45
  rw [← lintegral_indicator measurableSet_Ioc,← lintegral_indicator measurableSet_Ioc]
  apply lintegral_mono_ae
  filter_upwards [(ae_restrict_iff' measurableSet_Ioc).mp hs] with s hs'
  by_cases hr : s ∈ Ioc 0 r
  · rw [indicator_of_mem hr]
    by_cases h : s ∈ Ioc 0 t
    · have hsT : s ∈ Ioc 0 T := ⟨h.1,h.2.trans ht⟩
      rw [indicator_of_mem hsT]
      apply lintegral_mono_ae
      filter_upwards [hs' hsT] with y hy
      have hu : 0 ≤ u s ω y := hy.1
      have hv : u s ω y ≤ v s ω y := hy.2
      refine ENNReal.rpow_le_rpow ?_ hα.le
      rw [← ofReal_norm,← ofReal_norm]
      apply ENNReal.ofReal_le_ofReal
      rw [integrand45,ite_eq_left h,coef45,norm_mul,norm_mul,norm_mul,
        Real.norm_of_nonneg hu,Real.norm_of_nonneg (hu.trans hv)]
      exact (mul_le_of_le_one_right (mul_nonneg (norm_nonneg _) hu) (hf _)).trans
        (mul_le_mul_of_nonneg_left hv (norm_nonneg _))
    simp [integrand45,h,ENNReal.zero_rpow_of_pos hα]
  rw [indicator_of_notMem hr]
  exact bot_le

omit [IsProbabilityMeasure P] in
theorem root_bound45 {α : ℝ} (hα : 0 < α) (ht : t ≤ T)
    (hf : ∀ p, ‖f p‖ ≤ 1) (ho : Ordered45 P T u v)
    (hr : Root45 P α T c v) (r : ℝ≥0) :
    (∫⁻ ω, cost45 α r (integrand45 t c u f) ω ^ (1/α) ∂P) < ∞ := by
  apply lt_of_le_of_lt _ hr
  apply lintegral_mono_ae
  filter_upwards [cost_bound45 hα ht hf ho c r] with ω hw
  exact ENNReal.rpow_le_rpow hw (one_div_nonneg.mpr hα.le)

omit m in
theorem driver45 (hc : ∀ s ω y, y ∉ U → c s ω y = 0) (t : ℝ≥0) (u : ℝ≥0 → Ω → ℝ → ℝ)
    (f : ℝ≥0 × ℝ → ℝ) :
    markPart t U (Ioi 0) (scalarRead (backward c f) u) =
      Local16.driver (fun ω s y => integrand45 t c u f s ω y) := by
  funext z
  by_cases hs : z.2.1 ∈ Ioc 0 t
  · by_cases hy : z.2.2.1 ∈ U
    · by_cases hz : 0 < z.2.2.2
      · have h : z.2 ∈ Ioc 0 t ×ˢ U ×ˢ Ioi (0:ℝ) := ⟨hs,hy,hz⟩
        rw [markPart,indicator_of_mem h,Local16.driver,integrand45,ite_eq_left hs,
          max_eq_left hz.le,scalarRead,backward,smul_eq_mul,mul_comm z.2.2.2]
      have h : z.2 ∉ Ioc 0 t ×ˢ U ×ˢ Ioi (0:ℝ) := fun e => hz e.2.2
      rw [markPart,indicator_of_notMem h,Local16.driver,max_eq_right (le_of_not_gt hz),mul_zero]
    have h : z.2 ∉ Ioc 0 t ×ˢ U ×ˢ Ioi (0:ℝ) := fun e => hy e.2.1
    rw [markPart,indicator_of_notMem h,Local16.driver,integrand45,ite_eq_left hs,
      hc _ _ _ hy,zero_mul,zero_mul,zero_mul]
  have h : z.2 ∉ Ioc 0 t ×ˢ U ×ˢ Ioi (0:ℝ) := fun e => hs e.1
  rw [markPart,indicator_of_notMem h,Local16.driver,integrand45,ite_eq_right hs,zero_mul]

variable [F.IsComplete P] [F.IsRightContinuous]

theorem jump_true45 (hc : ∀ s ω y, y ∉ U → c s ω y = 0) (ht : t ≤ T)
    (hf : ∀ p, ‖f p‖ ≤ 1) (ho : Ordered45 P T u v)
    (hr : Root45 P a.val T c v)
    (hj : Compensated D (markPart t U (Ioi 0) (scalarRead (backward c f) u)) J) :
    Martingale J F P ∧ J 0 =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, IsCadlag (fun r => J r ω) := by
  refine ⟨?_,RegularizedBounds.jump_zero hj,?_⟩
  · rw [driver45 hc] at hj
    apply Local16.root_martingale hj
    intro r
    exact root_bound45 (zero_lt_one.trans a.property.1) ht hf ho hr r
  filter_upwards [hj.isIntegral.unique (D.integral_spec hj.localCost hj.predictable)] with ω hw
  rw [show (fun r => J r ω) = (fun r => D.integral hj.localCost hj.predictable r ω)
    from funext hw]
  exact D.integral_cadlag hj.localCost hj.predictable ω

/-- The physical Gaussian branch has no spatial support restriction on c.
Only the tested integrand is restricted to the active domain. -/
def WhiteRead45 (W : WhiteNoise P F) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (J : ℝ≥0 → Ω → ℝ) : Prop :=
  ∃ (p : PredictableField F H) (l : LocallySquareIntegrable P H),
    J = fun s ω => Real.sqrt 2 * localIntegral W p l s ω

theorem white_true45 (ht : t ≤ T) (hf : ∀ p, ‖f p‖ ≤ 1)
    (ho : Ordered45 P T u v) (hr : Root45 P 2 T c v)
    (hj : WhiteRead45 W (integrand45 t c u f) J) :
    Martingale J F P ∧ J 0 =ᵐ[P] 0 ∧ ∀ᵐ ω ∂P, IsCadlag (fun r => J r ω) := by
  let H := integrand45 t c u f
  obtain ⟨p,l,rfl⟩ := hj
  let M := fun s ω => Real.sqrt 2 * localIntegral W p l s ω
  obtain ⟨hi,hz,had,_,hs⟩ := localIntegral_spec W p l
  have ad : Adapted F M := by
    intro r
    let : MeasurableSpace Ω := F r
    exact measurable_const.mul (had r).measurable
  have hc (ω) : Continuous (fun s => M s ω) := continuous_const.mul (hi.1 ω)
  have h0 : M 0 = 0 := by funext ω; simp [M,hz]
  refine ⟨?_,ae_of_all _ (fun ω => congrFun h0 ω),ae_of_all _ fun ω => (hc ω).isCadlag⟩
  have sqb : Tail.SquareBound P F M (pathEnergy H) := by
    intro A B ha hb hab r hr'
    simpa only [M,← ofReal_norm,← ENNReal.ofReal_pow (abs_nonneg _), Real.norm_eq_abs,
      sq_abs] using Gaussian.stopped_energy_le W p l ha hb hab r hr'
  refine peak_true ad hc (fun n => (hs n).smul (Real.sqrt 2)) (local_end p l) ?_
  intro r
  have hmax := Tail.gaussian_max sqb hc h0
    (by intro s; let : MeasurableSpace Ω := F s; exact (ad s).eNorm)
    p.measurable_pathEnergy (pathEnergy_mono H)
    (Tail.clock_cap_of_integral (spatialEnergy H)) r le_rfl
  simp only [ENNReal.rpow_one] at hmax
  refine hmax.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
  have hb := root_bound45 (by norm_num : (0:ℝ)<2) ht hf ho hr r
  simpa only [cost_real45,← Tail.scalar_energy,Tail.energy,Tail.clock,ENNReal.rpow_two,H,
    NNReal.coe_zero] using hb

end Unified.Theory10.Window
