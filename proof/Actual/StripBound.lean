import Actual.StripMoment
import Actual.StripHolder
import Weighted.Absorb
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open PathSpace
def radius (T : ℕ) := ENNReal.ofReal (kernel_bounded T).choose

theorem radius_fin (T : ℕ) : radius T ≠ ∞ := ENNReal.ofReal_ne_top

theorem radius_bd (T : ℕ) (t : ℝ≥0) (x : ℝ) : ‖kernel T t x‖ₑ ≤ radius T := by
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal ((kernel_bounded T).choose_spec.2 t x)

theorem normP_eq (T : ℕ) (hv : Paths.PredictableField F.predictable v)
    (hr : represents P read (path v) v) :
    (fun ω => ‖X T v ω‖ₑ) =ᵐ[P] normP (Clock.spaceTime T) 2 (V v) := by
  filter_upwards [X_ae T hv hr] with ω hw
  rw [Lp.eNorm_def,eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Lp.stronglyMeasurable _).aestronglyMeasurable,normP,ENNReal.toReal_ofNat]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [hw] with z hz
  rw [hz,value,Real.eNorm_of_nonneg (NNReal.coe_nonneg _)]
  rfl

omit m in
theorem cost_restrict (A : H T →L[ℝ] H T) (b : Scheme a) (h : Admissible a γ)
    (k : ℕ) (v : Paths.Field Ω) (ω : Ω) (S : Set Plane) (hs : MeasurableSet S)
    {R : ℝ≥0∞} (hr : R ≠ ∞)
    (hR : ∀ z ∈ S, 0 < z.1 → z.1 ≤ (T:ℝ) → ‖A (kernel T z.1.toNNReal z.2)‖ₑ ≤ R) :
    (∫⁻ z in S, ‖amp A b γ k v ω z‖ₑ^a ∂Clock.spaceTime T)^(1/a) ≤
      R * normP ((Clock.spaceTime T).restrict S) a (coef b γ k v) ω := by
  have ha := zero_lt_one.trans h.lower
  have hh : (∫⁻ z in S, ‖amp A b γ k v ω z‖ₑ^a ∂Clock.spaceTime T) ≤
      R^a * (∫⁻ z in S, (coef b γ k v ω z)^a ∂Clock.spaceTime T) := by
    rw [← lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg ha.le hr)]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem hs,ae_restrict_of_ae (strip_ae T)] with z hz ht
    dsimp only [amp,coef]
    rw [eNorm_mul,Real.eNorm_of_nonneg (norm_nonneg _),ofReal_norm,
      Real.eNorm_of_nonneg ENNReal.toReal_nonneg,ENNReal.ofReal_toReal (coef_fin _ _ _ _ _),
      ENNReal.mul_rpow_of_nonneg _ _ ha.le]
    exact mul_le_mul_left (ENNReal.rpow_le_rpow (hR z hz ht.1 (by simpa using ht.2)) ha.le) _
  apply (ENNReal.rpow_le_rpow hh (by positivity : 0 ≤ 1/a)).trans_eq
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),one_div,ENNReal.rpow_rpow_inv ha.ne',normP,one_div]

omit m in
theorem cost_id (T : ℕ) (b : Scheme a) (h : Admissible a γ) (k : ℕ) (v : Paths.Field Ω) (ω : Ω) :
    costInt (ContinuousLinearMap.id ℝ (H T)) b γ k v ω ^ (1/a) ≤
      radius T * normP (Clock.spaceTime T) a (coef b γ k v) ω := by
  have he := cost_restrict (ContinuousLinearMap.id ℝ (H T)) b h k v ω univ MeasurableSet.univ
    (radius_fin T) (fun _ _ _ _ => radius_bd T _ _)
  rwa [Measure.restrict_univ] at he

theorem init_bound (T : ℕ) (μ : FiniteMeasure ℝ) (hk : 0 < k) (A : H T →L[ℝ] H T) :
    ‖A (deterministic T μ hk)‖ₑ ≤
      ∫⁻ y, ‖A (kernel T 0 y)‖ₑ * ENNReal.ofReal (HeatStart.evolve μ (1/(k:ℝ)) y) := by
  let x := A (deterministic T μ hk)
  have he : ⟪x,x⟫ = ∫ y, ⟪x,A (kernel T 0 y)⟫ * HeatStart.evolve μ (1/(k:ℝ)) y := by
    rw [show ⟪x,x⟫ = ⟪A.adjoint x,deterministic T μ hk⟫ from (A.adjoint_inner_left _ _).symm,
      L2.inner_def]
    simp_rw [← A.adjoint_inner_left]
    refine Eq.trans ?_ (pulse_inner (initial μ hk) (A.adjoint x)).2
    apply integral_congr_ae
    filter_upwards [deterministic_ae T μ hk,strip_ae T] with z hz ht
    rw [Real.inner_apply,hz,initial_heat _ _ ht.1,mul_comm]
  by_cases hx : x = 0
  · change ‖x‖ₑ ≤ _
    simp [hx]
  have hn : ‖x‖ₑ ≠ 0 := by simpa using hx
  refine (ENNReal.mul_le_mul_iff_right hn (show ‖x‖ₑ ≠ ∞ from eNorm_ne_top)).mp ?_
  change ‖x‖ₑ * ‖x‖ₑ ≤ _
  rw [← lintegral_const_mul' _ _ (show ‖x‖ₑ ≠ ∞ from eNorm_ne_top)]
  have hsq : ‖x‖ₑ * ‖x‖ₑ = ‖⟪x,x⟫‖ₑ := by
    rw [real_inner_self_eq_norm_sq,sq,eNorm_mul,Real.eNorm_of_nonneg (norm_nonneg _),ofReal_norm]
  rw [hsq,he]
  apply (eNorm_integral_le_lintegral_eNorm _).trans
  apply lintegral_mono
  intro y
  dsimp only
  rw [eNorm_mul,Real.eNorm_of_nonneg (HeatStart.nonneg ..),← mul_assoc]
  exact mul_le_mul_left (by
    rw [← ofReal_norm,← ofReal_norm,← ofReal_norm,← ENNReal.ofReal_mul (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (norm_inner_le_norm ..)) _

theorem init_mass (μ : FiniteMeasure ℝ) (hk : 0 < k) :
    (∫⁻ y, ENNReal.ofReal (HeatStart.evolve μ (1/(k:ℝ)) y)) = μ.toMeasure univ := by
  rw [← ofReal_integral_eq_lintegral_ofReal (HeatStart.integrable μ (by positivity))
    (ae_of_all _ (HeatStart.nonneg μ _)),HeatStart.mass μ (by positivity),Measure.real,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem deterministic_bound (T : ℕ) (μ : FiniteMeasure ℝ) (hk : 0 < k) :
    ‖deterministic T μ hk‖ₑ ≤ radius T * μ.toMeasure univ := by
  refine (init_bound T μ hk (ContinuousLinearMap.id ℝ (H T))).trans ?_
  rw [← init_mass μ hk,← lintegral_const_mul' _ _ (radius_fin T)]
  exact lintegral_mono fun y => mul_le_mul_left (radius_bd T 0 y) _

end SHEClosed.Actual.Tight
