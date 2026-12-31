import Actual.Transfer

open MeasureTheory Set Unified SHEClosed.Joint SHEClosed.Conditional Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {E : Type*} [TopologicalSpace E]
    {read : E → ℝ≥0 → ℝ → ℝ≥0} {t : ℝ}

def realRead (read : E → ℝ≥0 → ℝ → ℝ≥0) (e : E) (z : ℝ × ℝ) : ℝ :=
  read e z.1.toNNReal z.2

/-- Only the L¹ coordinate of the finite scheme topology is used. -/
structure L1Read (read : E → ℝ≥0 → ℝ → ℝ≥0) : Prop where
  integrable : ∀ e t, 0 ≤ t → Integrable (realRead read e) (boxMeasure t)
  continuous : ∀ e t, 0 ≤ t → Tendsto (fun e' =>
    ∫ z, ‖realRead read e' z - realRead read e z‖ ∂boxMeasure t) (𝓝 e) (𝓝 0)

theorem smear_cont (h : L1Read read) (ht : 0 ≤ t) {g : ℝ × ℝ → ℝ} {B : ℝ}
    (hg : Measurable g) (hb : ∀ᵐ z ∂boxMeasure t, ‖g z‖ ≤ B) :
    Continuous fun e => ∫ z, realRead read e z * g z ∂boxMeasure t := by
  have hi (e) := (h.integrable e t ht).mul_bdd hg.aestronglyMeasurable hb
  apply continuous_iff_continuousAt.mpr
  intro e
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  have htend := (h.continuous e t ht).mul_const B
  rw [zero_mul] at htend
  apply squeeze_zero (fun _ => norm_nonneg _) _ htend
  intro e'
  rw [← integral_sub (hi e') (hi e),← integral_mul_const]
  apply (norm_integral_le_integral_norm _).trans
  apply integral_mono_ae ((hi e').sub (hi e)).norm
    (((h.integrable e' t ht).sub (h.integrable e t ht)).norm.mul_const _)
  filter_upwards [hb] with z hz
  simp only [Pi.sub_apply,← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_left hz (norm_nonneg _)

theorem pair_int (h : L1Read read) (ht : 0 ≤ t) (f : ℝ →ᵇ ℝ) (e : E) :
    IntegrableOn (pairing read f e) (Ioc 0 t) :=
  ((h.integrable e t ht).mul_bdd (f.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun z => f.norm_coe_le_norm z.2)).integral_prod_left

theorem pair_cont (h : L1Read read) (ht : 0 ≤ t) (f : ℝ →ᵇ ℝ)
    {w : ℝ → ℝ} {B : ℝ} (hm : Measurable w) (hw : ∀ s ∈ Ioc 0 t, ‖w s‖ ≤ B) :
    Continuous fun e => ∫ s in Ioc 0 t, w s * pairing read f e s := by
  let g := fun z : ℝ × ℝ => w z.1 * f z.2
  have hg : Measurable g := (hm.comp measurable_fst).mul (f.continuous.measurable.comp measurable_snd)
  have hb : ∀ᵐ z ∂boxMeasure t, ‖g z‖ ≤ B*‖f‖ := by
    have hh : ∀ᵐ z ∂boxMeasure t, z.1 ∈ Ioc 0 t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hh] with z hz
    rw [show g z = _ from rfl,norm_mul]
    have hx := hw z.1 hz
    exact mul_le_mul hx (f.norm_coe_le_norm _) (norm_nonneg _) ((norm_nonneg _).trans hx)
  refine (smear_cont h ht hg hb).congr (fun e => ?_)
  rw [boxMeasure,integral_prod _ ((h.integrable e t ht).mul_bdd hg.aestronglyMeasurable hb)]
  apply integral_congr_ae
  filter_upwards with s
  rw [pairing,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with y
  simp only [realRead,g]
  ring

theorem primitive_int (h : L1Read read) (ht : 0 ≤ t) (g : ℝ →ᵇ ℝ) (e : E) :
    IntegrableOn (fun s => ∫ r in (0:ℝ)..s, pairing read g e r) (Ioc 0 t) ∧
      (∫ s in Ioc 0 t, ∫ r in (0:ℝ)..s, pairing read g e r) =
        ∫ s in Ioc 0 t, (t-s) * pairing read g e s := by
  obtain ⟨hi,_,he⟩ := triangle_integral (pair_int h ht g e)
  have heq : (fun s => ∫ r in (0:ℝ)..s, pairing read g e r) =ᵐ[volume.restrict (Ioc 0 t)]
      (fun s => ∫ r in Ioc 0 s, pairing read g e r) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs using intervalIntegral.integral_of_le hs.1.le
  exact ⟨hi.congr heq.symm,(integral_congr_ae heq).trans he⟩

theorem residual_int (h : L1Read read) (ht : 0 ≤ t) (f g : ℝ →ᵇ ℝ) (e : E) :
    IntervalIntegrable (driftResidual (pairing read f) (pairing read g) e) volume 0 t := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  exact (pair_int h ht f e).sub (Integrable.const_mul (primitive_int h ht g e).1 _)

theorem residual_cont (h : L1Read read) (ht : 0 ≤ t) (f g : ℝ →ᵇ ℝ) :
    Continuous (fun e => ∫ s in (0:ℝ)..t, driftResidual (pairing read f) (pairing read g) e s) := by
  have hf := pair_cont h ht f (w:=fun _ => 1) measurable_const (fun _ _ => le_rfl)
  have hg := pair_cont h ht g (w:=fun s => t-s) (B:=t) (by fun_prop) (fun s hs => by
    rw [Real.norm_of_nonneg (sub_nonneg.mpr hs.2)]
    exact sub_le_self _ hs.1.le)
  refine (hf.sub ((continuous_const (y:=(1/2:ℝ))).mul hg)).congr (fun e => ?_)
  simp only [one_mul,intervalIntegral.integral_of_le ht,driftResidual]
  rw [integral_sub (pair_int h ht f e) (Integrable.const_mul (primitive_int h ht g e).1 _),
    integral_const_mul,(primitive_int h ht g e).2]
  rfl
end SHEClosed.Actual
