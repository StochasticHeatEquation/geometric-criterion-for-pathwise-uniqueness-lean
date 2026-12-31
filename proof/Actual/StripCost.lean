import Actual.StripMean
import Actual.VectorTail
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
variable {C : ℝ≥0∞}

omit m in
theorem dominated_spent (L : Layer δ k) (hc : C ≠ ∞) (hs : ScaleBound δ (weight L) a C)
    (ha : 0 < a) {f : Ω → Plane → ℝ} {g : Ω × Point → ℝ} (ω : Ω) (hm : Measurable (f ω))
    (hdom : ∀ p : Point, |g (ω,p)| ≤ |lift (weight L) f (ω,p)|)
    {l : ℝ} (hl : 0 < l) (R : ℝ≥0) :
    spent δ (fun z => g z / l) ω R ≤
      C * ((∫⁻ z, ‖f ω z‖ₑ^a ∂Clock.spaceTime R) / ENNReal.ofReal (l^a)) := by
  let u := fun i z => f i z / l
  have hu : Measurable (u ω) := hm.div_const _
  have he := lift_spent (Limit.weight_meas L) hc hs (f:=u) (u:=fun _ _ => 0)
    ω hu measurable_const ha R
  rw [gap_eq ha hu measurable_const,one_div,ENNReal.rpow_inv_rpow ha.ne'] at he
  have heq : (∫⁻ z, ‖u ω z - 0‖ₑ^a ∂Clock.spaceTime R) =
      (∫⁻ z, ‖f ω z‖ₑ^a ∂Clock.spaceTime R) / ENNReal.ofReal (l^a) := by
    rw [ENNReal.div_eq_inv_mul,← lintegral_const_mul _ (hm.eNorm.pow_const _)]
    apply lintegral_congr
    intro z
    simp only [u,sub_zero,Real.eNorm_eq_ofReal_abs,abs_div,abs_of_pos hl,
      ENNReal.ofReal_div_of_pos hl,ENNReal.div_rpow_of_nonneg _ _ ha.le,
      ENNReal.ofReal_rpow_of_nonneg hl.le ha.le]
    rw [ENNReal.div_eq_inv_mul]
  rw [heq] at he
  refine le_trans ?_ he
  apply lintegral_mono
  intro p
  have hd : ‖g (ω,p)/l‖ₑ ≤ ‖(lift (weight L) u - lift (weight L) (fun (_ : Ω) _ => 0)) (ω,p)‖ₑ := by
    simp only [Real.eNorm_eq_ofReal_abs,Pi.sub_apply,lift,u,zero_mul,sub_zero,div_mul_eq_mul_div,
      abs_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hdom p) (abs_nonneg _))
  exact min_le_min (pow_le_pow_left hd 2) hd

def amp (A : H T →L[ℝ] H T) (b : Scheme a) (γ : ℝ) (k : ℕ) (v : Paths.Field Ω) (ω : Ω) (z : Plane) :=
  ‖A (kernel T z.1.toNNReal z.2)‖ * (coefficient b γ k z.2 (v z.1.toNNReal ω z.2)).toReal

def costInt (A : H T →L[ℝ] H T) (b : Scheme a) (γ : ℝ) (k : ℕ) (v : Paths.Field Ω) (ω : Ω) :=
  ∫⁻ z, ‖amp A b γ k v ω z‖ₑ^a ∂Clock.spaceTime T

theorem amp_meas (A : H T →L[ℝ] H T) (b : Scheme a) (γ : ℝ) (k : ℕ)
    (hp : Paths.PredictableField F.predictable v) :
    Measurable (Function.uncurry (amp A b γ k v)) := by
  have hk := (A.continuous.comp (kernel_cont T)).norm.measurable
  exact (hk.comp
    ((measurable_real_toNNReal.comp measurable_snd.fst).prodMk measurable_snd.snd)).mul
    (clip_meas b γ k measurable_snd.snd (SHEClosed.Weighted.field_measurable F hp))

def noiseCoord (L : Layer δ k) (b : Scheme a) (γ : ℝ) (v : Paths.Field Ω) (w : H T) :=
  lift (weight L) (part b γ (test w) (slices v) k)

omit m in
theorem noise_zero (L : Layer δ k) (b : Scheme a) (γ : ℝ) (v : Paths.Field Ω) (w : H T)
    (z : Ω × Point) (hz : z.2.1 ∉ Ioc 0 (T:ℝ≥0)) : noiseCoord L b γ v w z = 0 := by
  simp [noiseCoord,lift,part,test,hz]

omit m in
theorem noise_dom {ι : Type*} (e : HilbertBasis ι ℝ (H T)) (s : Finset ι) (L : Layer δ k)
    (A : H T →L[ℝ] H T) (b : Scheme a) (γ : ℝ) (v : Paths.Field Ω) (z : Ω × Point) :
    |Real.sqrt (∑ i : s, (noiseCoord L b γ v (A.adjoint (e i)) z)^2)| ≤
      |lift (weight L) (amp A b γ k v) z| := by
  by_cases hz : z.2.1 ∈ Ioc 0 (T:ℝ≥0)
  · let c := (coefficient b γ k z.2.2.1 (v z.2.1 z.1 z.2.2.1)).toReal * weight L z.2.2.2
    let y := A (kernel T z.2.1 z.2.2.1)
    have he (i : s) : noiseCoord L b γ v (A.adjoint (e i)) z = ⟪e i,y⟫ * c := by
      simp [noiseCoord,lift,part,slices,test,hz,ContinuousLinearMap.adjoint_inner_left,y,c,mul_assoc]
    simp_rw [he,mul_pow]
    have hsq := Tail.bessel e s y
    rw [← Finset.sum_finset_coe] at hsq
    rw [← Finset.sum_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    have he' : lift (weight L) (amp A b γ k v) z = ‖y‖ * c := by simp [lift,amp,y,c,mul_assoc]
    rw [he',Real.sqrt_le_iff,sq_abs,mul_pow ‖y‖ c]
    exact ⟨abs_nonneg _,mul_le_mul_of_nonneg_right hsq (sq_nonneg _)⟩
  · simp [fun w : H T => noise_zero L b γ v w z hz,abs_nonneg]

end SHEClosed.Actual.Tight
