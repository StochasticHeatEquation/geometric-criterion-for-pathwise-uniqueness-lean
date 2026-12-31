import L13Domains
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/- Chapman--Kolmogorov for the actual B115 heat rows at every start,
   hence composition on unrestricted spatial L². -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Analytic
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open OrderChain.Rank (H)
set_option maxHeartbeats 700000

variable {D : Domain} {a b : ℝ} {r s t : ℝ≥0}

def rowLaw (D : Domain) (d : ℝ) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun x := volume.withDensity (fun y => ENNReal.ofReal (analyticKernel D d x y))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro U hU
    simp only [withDensity_apply _ hU]
    have hm : Measurable (fun z : ℝ × ℝ => ENNReal.ofReal (analyticKernel D d z.1 z.2)) :=
      ((analyticKernel_joint D).comp
        ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)).ennreal_ofReal
    exact hm.lintegral_prod_right' (ν:=volume.restrict U)

lemma rowLaw_apply (hD : ValidDomain D) (ha : 0 < a) (x : ℝ) :
    rowLaw D a x = (window D).trans canonicalWiener (a,x) :=
  transition hD ha x

lemma law_add (hD : ValidDomain D) (ha : 0 < a) (hb : 0 < b) :
    rowLaw D (a+b) = (rowLaw D b).comp (rowLaw D a) := by
  apply ProbabilityTheory.Kernel.ext
  intro x
  apply Measure.ext
  intro U hU
  rw [ProbabilityTheory.Kernel.comp_apply' _ _ _ hU,rowLaw_apply hD (add_pos ha hb),
    rowLaw_apply hD ha]
  simp_rw [rowLaw_apply hD hb]
  simpa only [NNReal.coe_add,Real.coe_toNNReal _ ha.le,Real.coe_toNNReal _ hb.le] using
    canonical_trans_semigroup (window D) a.toNNReal b.toNNReal x hU

lemma rowLaw_density (hD : ValidDomain D) (ha : 0 < a) (x : ℝ) (f : ℝ → ℝ) :
    (∫ y, f y ∂rowLaw D a x) = ∫ y, analyticKernel D a x y * f y := by
  have hm : Measurable (fun y => ENNReal.ofReal (analyticKernel D a x y)) :=
    ((analyticKernel_joint D).comp ((measurable_const (a:=(a,x))).prodMk measurable_id)).ennreal_ofReal
  have he := integral_withDensity_eq_integral_toReal_smul (μ:=volume) hm
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) f
  simp only [ENNReal.toReal_ofReal (nonneg hD ha x _),smul_eq_mul] at he
  exact he

lemma row_mem (hD : ValidDomain D) (ha : 0 < a) (x : ℝ) :
    MemLp (analyticKernel D a x) 2 volume := by
  have h := (HeatStep.rows (domProof D hD) (Real.toNNReal_pos.mpr ha)).row x
  change MemLp (fun y => analyticKernel D ((a.toNNReal:ℝ)-(0:ℝ≥0)) x y) 2 volume at h
  simpa only [Real.coe_toNNReal _ ha.le,NNReal.coe_zero,sub_zero] using h

lemma rowLaw_integrable (hD : ValidDomain D) (ha : 0 < a) (x : ℝ)
    {f : ℝ → ℝ} (hf : MemLp f 2 volume) : Integrable f (rowLaw D a x) := by
  have hm : Measurable (fun y => ENNReal.ofReal (analyticKernel D a x y)) :=
    ((analyticKernel_joint D).comp ((measurable_const (a:=(a,x))).prodMk measurable_id)).ennreal_ofReal
  apply (integrable_withDensity_iff (μ:=volume) hm (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mpr
  simp only [ENNReal.toReal_ofReal (nonneg hD ha x _)]
  exact hf.integrable_mul (row_mem hD ha _)

theorem row_comp (hD : ValidDomain D) (ha : 0 < a) (hb : 0 < b)
    (x : ℝ) {f : ℝ → ℝ} (hf : MemLp f 2 volume) :
    (∫ y, analyticKernel D (a+b) x y * f y) =
      ∫ z, analyticKernel D a x z * (∫ y, analyticKernel D b z y * f y) := by
  have hi := rowLaw_integrable hD (add_pos ha hb) x hf
  rw [law_add hD ha hb] at hi
  rw [← rowLaw_density hD (add_pos ha hb),law_add hD ha hb,
    ProbabilityTheory.Kernel.integral_comp hi,rowLaw_density hD ha]
  simp_rw [rowLaw_density hD hb]

theorem op_comp (hD : ValidDomain D) (hr : r ≤ s) (hs : s ≤ t) (x : H) :
    op hD s t (op hD r s x) = op hD r t x := by
  rcases hr.eq_or_lt with hr|hr
  · subst s
    simp [op,Spatial.heat]
  rcases hs.eq_or_lt with hs|hs
  · subst t
    simp [op,Spatial.heat]
  apply Lp.ext
  filter_upwards [formula hD hs (op hD r s x),formula hD (hr.trans hs) x] with z hz hz'
  rw [hz,hz',show (t:ℝ) - r = ((t:ℝ)-s) + ((s:ℝ)-r) by ring,
    row_comp hD (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs))
      (sub_pos.mpr (NNReal.coe_lt_coe.mpr hr)) z (Lp.memLp x)]
  apply integral_congr_ae
  filter_upwards [formula hD hr x] with y hy
  rw [hy]

end OrderChain.Analytic
#check OrderChain.Analytic.row_comp
#check OrderChain.Analytic.op_comp
#print axioms OrderChain.Analytic.row_comp
#print axioms OrderChain.Analytic.op_comp
