import Unified.DotTakeover.GroupBoxContain
import Unified.DotTakeover.GroupBoxResult
import Unified.DotTakeover.GroupBoxAffine

/- The rescaling is the actual pushforward at T with residual scale
   b = 1-T. Keep the zero state, as the law is not killed here. -/
open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace SHEClosed.Actual.BoxTight
open Unified.Local17.Physical (FM focus focus_meas moment focus_moment centered moment_meas
  wide_time)
open SHEClosed.Joint (scaling)
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM}
    {T b : ℝ≥0} {a γ k H C L : ℝ} {n : ℕ}

def K (L : ℝ) := {μ : FM | L⁻¹ ≤ moment μ 1 ∧ moment μ 128 ≤ L}

theorem start_ne_zero (hL : 0 < L) (hx : μ ∈ K L) : μ ≠ 0 := by
  rintro rfl
  exact (inv_pos.mpr hL).not_ge (hx.1.trans (Unified.Local17.Physical.moment_zero 1).le)

def state (X : Paths.Process Ω) (T b : ℝ≥0) (k : ℝ) (w : Ω) :=
  focus b k 0 (X T w)

def density (X : Paths.Process Ω) (ht : 0 < T) (b : ℝ≥0) (k : ℝ) (w : Ω) (x : ℝ) :=
  ((b:ℝ)^(-k)).toNNReal * profile X ht (Real.sqrt b * x) w

def field (X : Paths.Process Ω) (ht : 0 < T) (b : ℝ≥0) (k : ℝ) (w : Ω) (x : ℝ) :=
  (density X ht b k w x : ℝ)

def output (X : Paths.Process Ω) (ht : 0 < T) (b : ℝ≥0) (k : ℝ) (w : Ω) :
    LocalL1 × ℝ≥0 :=
  (pack (field X ht b k w),(moment (state X T b k w) 128).toNNReal)

omit m in
theorem field_eq (X : Paths.Process Ω) (ht : 0 < T) (b : ℝ≥0) (k : ℝ) (w : Ω) (x : ℝ) :
    field X ht b k w x = (b:ℝ)^(-k) * (profile X ht (Real.sqrt b * x) w : ℝ) := by
  rw [field,density,NNReal.coe_mul,Real.coe_toNNReal ((b:ℝ)^(-k)) (by positivity)]

omit m in
theorem narrow {z : ℝ} (hb' : b ≤ 1) :
    |Real.sqrt b * z| ≤ |z| := by
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr (by exact_mod_cast hb'))

omit m in
theorem scaled_mem (hb' : b ≤ 1) {x : ℝ} (hx : x ∈ interval n) :
    Real.sqrt b * x ∈ interval n :=
  mem_interval.mpr ((narrow hb').trans (mem_interval.mp hx))

theorem density_joint {ht : 0 < T} (h : BoxClock.Statement P F X ht (interval n) H C)
    (b : ℝ≥0) (k : ℝ) :
    Measurable (Function.uncurry (density X ht b k)) := by
  have hm : Measurable (Function.uncurry (profile X ht)) :=
    h.measurable.mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  exact measurable_const.mul (hm.comp (f := fun p : Ω × ℝ => (Real.sqrt b * p.2,p.1)) (by fun_prop))

theorem density_id {ht : 0 < T} (h : BoxClock.Statement P F X ht (interval n) H C)
    (hb : 0 < b) (k : ℝ) :
    ∀ᵐ w ∂P, (state X T b k w : Measure ℝ) = Paths.densityMeasure (density X ht b k w) := by
  have hm : Measurable (Function.uncurry (profile X ht)) :=
    h.measurable.mono (MeasurableSpace.prod_mono le_rfl (F.le _)) le_rfl
  filter_upwards [h.density] with w hw
  have hp : Measurable (fun x => profile X ht x w) :=
    hm.comp (f := fun x => (x,w)) (measurable_id.prodMk measurable_const)
  have hh := Affine.focus_density hb k 0 hp hw
  simp only [zero_add] at hh
  exact hh

theorem field_integrable {ht : 0 < T} (h : BoxClock.Statement P F X ht (interval n) H C)
    (hb : 0 < b) (k : ℝ) :
    ∀ᵐ w ∂P, Integrable (field X ht b k w) := by
  filter_upwards [density_id h hb k] with w hw
  have hm : Measurable (density X ht b k w) :=
    (density_joint h b k).comp (f := fun x : ℝ => (w,x)) (measurable_const.prodMk measurable_id)
  unfold field
  exact density_integrable (state X T b k w) (v := density X ht b k w) hm hw

theorem output_meas [F.IsComplete P] {ht : 0 < T}
    (h : BoxClock.Statement P F X ht (interval n) H C) (had : Adapted F X)
    (hb : 0 < b) (k : ℝ) : Measurable (output X ht b k) := by
  have hf : Measurable (Function.uncurry (field X ht b k)) :=
    NNReal.continuous_coe.measurable.comp (density_joint h b k)
  have hu := pack_meas (F:=F) hf (field_integrable h hb k)
  have my := (moment_meas (by norm_num : (0:ℝ)<128)).comp
    ((focus_meas b k 0).comp (show Measurable (X T) from had.measurable))
  exact hu.prodMk (measurable_real_toNNReal.comp my)

theorem field_mean {ht : 0 < T} (h : BoxClock.Statement P F X ht (interval n) H C)
    (hb' : b ≤ 1) (k : ℝ) {x : ℝ} (hx : x ∈ interval n) :
    (∫⁻ w, ‖field X ht b k w x‖ₑ ∂P) ≤ ENNReal.ofReal ((b:ℝ)^(-k)*|C|) := by
  have hi := (h.integrable (Real.sqrt b * x)).const_mul ((b:ℝ)^(-k))
  have hn : ∀ w, 0 ≤ (b:ℝ)^(-k) * (profile X ht (Real.sqrt b * x) w : ℝ) :=
    fun _ => mul_nonneg (Real.rpow_nonneg b.val_nonneg _) (NNReal.coe_nonneg _)
  simp_rw [field_eq]
  rw [lintegral_congr (fun w => Real.eNorm_of_nonneg (hn w))]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn),integral_const_mul]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    ((h.mean _ (scaled_mem hb' hx)).trans (le_abs_self _)) (Real.rpow_nonneg b.val_nonneg _))

theorem field_diff {ht : 0 < T} (h : BoxClock.Statement P F X ht (interval n) H C)
    (hb' : b ≤ 1) (k : ℝ) (hH : 0 < H) {x y : ℝ} (hx : x ∈ interval n)
    (hy : y ∈ interval n) (hxy : |x-y| ≤ 1) :
    (∫⁻ w, ‖field X ht b k w x - field X ht b k w y‖ₑ ∂P) ≤
      ENNReal.ofReal ((b:ℝ)^(-k)*|C| * |x-y|^H) := by
  have hd : |Real.sqrt b*x-Real.sqrt b*y| ≤ |x-y| := by rw [← mul_sub]; exact narrow hb'
  have hp := h.increments _ (scaled_mem hb' hx) _ (scaled_mem hb' hy) (hd.trans hxy)
  have hb₀ : 0 ≤ (b:ℝ)^(-k) := Real.rpow_nonneg b.val_nonneg _
  have hi : Integrable (fun w => |(profile X ht (Real.sqrt b*x) w : ℝ) -
      profile X ht (Real.sqrt b*y) w|) P :=
    ((h.integrable _).sub (h.integrable _)).abs
  simp_rw [field_eq,← mul_sub,Real.eNorm_eq_ofReal_abs,abs_mul,abs_of_nonneg hb₀]
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul ((b:ℝ)^(-k)))
    (ae_of_all _ fun _ => mul_nonneg hb₀ (abs_nonneg _)),integral_const_mul,mul_assoc]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul (le_abs_self C)
      (Real.rpow_le_rpow (abs_nonneg _) hd hH.le) (by positivity) (abs_nonneg _))) hb₀)

end SHEClosed.Actual.BoxTight
#print axioms SHEClosed.Actual.BoxTight.density_id
#print axioms SHEClosed.Actual.BoxTight.output_meas
#print axioms SHEClosed.Actual.BoxTight.field_diff
