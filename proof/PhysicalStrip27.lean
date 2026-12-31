import PhysicalStage27
import G19KilledRules

noncomputable section
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.Physical27
open Unified.Conv
open scoped Unified.Conv
open SHEUnified.Group19.Killed

theorem strip_le_volume (t T : ℝ≥0) : strip t T ≤ (volume : Measure Point) := by
  rw [Measure.volume_eq_prod ℝ ℝ]
  exact Measure.prod_mono Measure.restrict_le_self le_rfl

def project (t T : ℝ≥0) (X : Space) : H t T :=
  ((Lp.memLp X).mono_measure (strip_le_volume t T)).toLp _

theorem project_ae (t T : ℝ≥0) (X : Space) :
    ⇑(project t T X) =ᵐ[strip t T] X :=
  ((Lp.memLp X).mono_measure (strip_le_volume t T)).coeFn_toLp

theorem project_norm (t T : ℝ≥0) (X : Space) : ‖project t T X‖ ≤ ‖X‖ := by
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (project_ae t T X)]
  exact ENNReal.toReal_mono (Lp.memLp X).eLpNorm_lt_top.ne
    (eLpNorm_mono_measure _ (strip_le_volume t T))

theorem project_lipschitz (t T : ℝ≥0) : LipschitzWith 1 (project t T) := by
  refine LipschitzWith.of_dist_le_mul fun X Y => ?_
  have sub : project t T X - project t T Y = project t T (X-Y) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_sub (project t T X) (project t T Y),
      project_ae t T X,project_ae t T Y,project_ae t T (X-Y),
      (Lp.coeFn_sub X Y).filter_mono (ae_mono (strip_le_volume t T))] with p ha hb hc hd he
    simp only [ha,hd,he,Pi.sub_apply,hb,hc]
  rw [dist_eq_norm,dist_eq_norm,NNReal.coe_one,one_mul,sub]
  exact project_norm t T (X-Y)

namespace Flow
variable (K : Flow)

/-- Same convention as Conv.atom. The terminal slice is null for the strip
    measure. The separate scalar read retains the post-noise terminal value. -/
def column (T : ℝ≥0) (p q : Point) : ℝ :=
  if (p.1.toNNReal:ℝ) < q.1 ∧ q.1 < (T:ℝ) then
    K.row (p.1.toNNReal,p.2) q else 0

theorem column_meas (T : ℝ≥0) : Measurable (Function.uncurry (K.column T)) := by
  have h : Measurable (fun z : Point × Point => (z.1.1.toNNReal:ℝ)) :=
    NNReal.continuous_coe.measurable.comp measurable_fst.fst.real_toNNReal
  exact Measurable.ite ((measurableSet_lt h measurable_snd.fst).inter
    (measurableSet_lt measurable_snd.fst measurable_const))
      (K.joint.comp ((h.prodMk measurable_fst.snd).prodMk measurable_snd)) measurable_const

theorem column_dom (T : ℝ≥0) (p : Point) :
    ∀ᵐ q ∂(volume : Measure Point), ‖K.column T p q‖ ≤ ‖Conv.atom T p.1.toNNReal p.2 q‖ := by
  filter_upwards [Conv.atom_ae T p.1.toNNReal p.2] with q he
  rw [he,column]
  split
  next h =>
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact K.dom (p.1.toNNReal,p.2) q h.1
  exact le_rfl

theorem column_mem (T : ℝ≥0) (p : Point) : MemLp (K.column T p) 2 volume :=
  (Lp.memLp (Conv.atom T p.1.toNNReal p.2)).mono
    ((K.column_meas T).comp measurable_prodMk_left).aestronglyMeasurable (K.column_dom T p)

def vector (T : ℝ≥0) (p : Point) : Space := (K.column_mem T p).toLp _

theorem vector_read (T : ℝ≥0) (g : Space) : Measurable (fun p => ⟪g,K.vector T p⟫) := by
  have hm : Measurable (fun z : Point × Point => K.column T z.1 z.2 * g z.2) :=
    (K.column_meas T).mul ((Lp.stronglyMeasurable g).measurable.comp measurable_snd)
  have he : (fun p => ⟪g,K.vector T p⟫) =
      fun p => ∫ q, K.column T p q * g q ∂volume := by
    funext p
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(K.column_mem T p).coeFn_toLp] with q hq
    simp [vector,hq,mul_comm]
  rw [he]
  exact (hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).measurable

theorem vector_meas (T : ℝ≥0) : Measurable (K.vector T) := by
  classical
  obtain ⟨w,hw⟩ := exists_seq_tendsto (atTop : Filter (Finset Conv.indices))
  apply measurable_of_tendsto_metrizable (f:=fun n p =>
    ∑ i ∈ w n, (Conv.basis.repr (K.vector T p)) i • Conv.basis i)
  · intro n
    apply Finset.measurable_fun_sum
    intro i _
    simp only [HilbertBasis.repr_apply_apply]
    exact (K.vector_read T (Conv.basis i)).smul measurable_const
  exact tendsto_pi_nhds.mpr fun p => (Conv.basis.hasSum_repr (K.vector T p)).comp hw

def onStrip (t T : ℝ≥0) (p : Point) : H t T := project t T (K.vector T p)

theorem onStrip_ae (t T : ℝ≥0) (p : Point) :
    ⇑(K.onStrip t T p) =ᵐ[strip t T] K.column T p :=
  (project_ae t T _).trans ((K.column_mem T p).coeFn_toLp.filter_mono
    (ae_mono (strip_le_volume t T)))

theorem onStrip_bound (t T : ℝ≥0) : KernelBound (K.onStrip t T) := by
  obtain ⟨B,hB⟩ := Conv.atom_bdd T
  refine ⟨(project_lipschitz t T).continuous.comp_stronglyMeasurable
    (K.vector_meas T).stronglyMeasurable, B, (norm_nonneg _).trans (hB 0 0), ?_⟩
  intro p
  refine (project_norm t T _).trans (le_trans ?_ (hB p.1.toNNReal p.2))
  rw [Lp.norm_def,Lp.norm_def]
  apply ENNReal.toReal_mono (Lp.memLp _).eLpNorm_lt_top.ne
  apply eLpNorm_mono_ae (Lp.memLp _).aestronglyMeasurable
  filter_upwards [(K.column_mem T p).coeFn_toLp,K.column_dom T p] with q he hq
  unfold vector
  rw [he]
  exact hq

end Flow
end Unified.Physical27
