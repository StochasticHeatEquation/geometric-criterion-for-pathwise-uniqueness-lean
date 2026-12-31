import L14Gap.Price
import Group12Main.TerminalSpectral
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal SHEUnified.Group12.Increment
open SHEUnified.ZoomBridge
namespace SHEUnified.L14Gap
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ b k s t a d : ℝ} {μ ν : FM} {K : Law}
local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000


theorem interpolate (hb : b ∈ Ioo (0:ℝ) 1) (hd : 0 < d) (ha : 0 < a) :
    ∃ B : ℝ, 0 < B ∧ ∀ μ, mom μ 128 ≤ B*mom μ d + a*mom μ (outerWidth b) := by
  have pn : (0:ℝ) < 128 := by norm_num
  have ho := pn.trans (outerWidth_gt hb)
  obtain ⟨R,hr,out⟩ := narrow_outside pn (outerWidth_gt hb) ha
  let A := (Real.sqrt (2*Real.pi*128))⁻¹
  let c := (Real.sqrt (2*Real.pi*d))⁻¹ * Real.exp (-R^2 / (2*d))
  have pc : 0 < c := by unfold c; positivity
  have pa : 0 < A := by unfold A; positivity
  refine ⟨A/c,div_pos pa pc,fun μ => ?_⟩
  unfold Unified.Local17.Physical.moment
  rw [← integral_const_mul,← integral_const_mul,
    ← integral_add ((moment_int μ hd).const_mul _) ((moment_int μ ho).const_mul _)]
  apply integral_mono (moment_int μ pn)
    (((moment_int μ hd).const_mul _).add ((moment_int μ ho).const_mul _))
  intro x
  dsimp only
  by_cases hx : x ∈ Icc (-R) R
  · apply le_add_of_le_of_nonneg _ (mul_nonneg ha.le (heatKernel_nonneg _ _))
    have up : heatKernel 128 x ≤ A := by
      rw [heatKernel,ite_eq_left pn]
      exact mul_le_of_le_one_right pa.le (Real.exp_le_one_iff.mpr
        (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by norm_num)))
    have low : c ≤ heatKernel d x := by
      rw [heatKernel,ite_eq_left hd]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.exp_le_exp.mpr
      apply div_le_div_of_nonneg_right _ (by positivity)
      nlinarith [hx.1,hx.2]
    exact up.trans ((div_mul_cancel₀ A pc.ne').symm.le.trans
      (mul_le_mul_of_nonneg_left low (div_pos pa pc).le))
  exact le_add_of_nonneg_of_le (mul_nonneg (div_pos pa pc).le (heatKernel_nonneg _ _))
    (out x hx)

theorem small_on_cut (actual : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1)
    {p : Measure (FM × FM)} [IsProbabilityMeasure p]
    (hm : ν.toMeasure ≤ μ.toMeasure)
    (x : p.map Prod.fst = full K (powerIndex α γ) b μ)
    (u : p.map Prod.snd = full K (powerIndex α γ) b ν)
    (op : ∀ᵐ z ∂p, z ∈ ordered)
    {G : Set (FM × FM)} (mg : MeasurableSet G) {B ε η : ℝ}
    (hd : 0 < d) (pe : 0 < ε) (pb : 0 < B)
    (bound : ∀ z, mom z 128 ≤ B*mom z d + ε*mom z (outerWidth b))
    (price : ε * b ^ (-powerIndex α γ) = η^8/2)
    (good : ∀ z ∈ G, B * (mom z.1 d - mom z.2 d) ≤ η^8/2 * gap μ ν) :
    (∫ z in G, gap z.1 z.2 ∂p) ≤ η^8 * gap μ ν := by
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have heat := fun ξ => ((actual_states actual).1 ξ).heat b bi
  have int := (distance_mean bi (heat μ) (heat ν) measurable_fst measurable_snd x u hm op).1
  obtain ⟨j,avg⟩ := pulled_difference actual hb x u hm op
  let W := fun z : FM × FM => mom (variation z.1 z.2) (outerWidth b)
  let T := η^8/2 * gap μ ν
  have ii : Integrable (fun z => T + ε*W z) p := (integrable_const T).add (j.const_mul _)
  have nt : 0 ≤ T := mul_nonneg (by positivity) (tail_nonneg _ _)
  have h : (∫ z in G, gap z.1 z.2 ∂p) ≤ ∫ z in G, T + ε*W z ∂p := by
    apply integral_mono_ae int.integrableOn ii.integrableOn
    filter_upwards [ae_restrict_of_ae op,ae_restrict_mem mg] with z ho hz
    refine (bound (variation z.1 z.2)).trans (add_le_add ?_ le_rfl)
    rw [ordered_variation ho hd]
    exact good z hz
  refine h.trans ((setIntegral_le_integral ii
    (ae_of_all _ fun z => add_nonneg nt (mul_nonneg pe.le (tail_nonneg _ _)))).trans_eq ?_)
  rw [integral_add (integrable_const _) (j.const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,avg,← mul_assoc,price]
  unfold T
  ring

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.interpolate
#print axioms SHEUnified.L14Gap.small_on_cut
