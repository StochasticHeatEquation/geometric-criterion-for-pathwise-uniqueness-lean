import Unified.Local18.Stops09
import Unified.BridgeSolution
import Unified.PoissonJump
import Unified.Ucp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Isolated reuse of Theory09.Coefficient and Stopping (e73e53985),
Local16.Mass (7e979659d), Local17.TraceRegular and BandVisits (eb315d459).
The latter pair replays PositiveJumps and BandVisits (24c8b2aa). -/
noncomputable section
open MeasureTheory Filter Set SheTheorem Topology
open scoped NNReal ENNReal
namespace Unified.Local18.Cuts

section
open Real

def weight (h k x y : ℝ) : ℝ := h ^ (-k) * heatKernel h (x-y)

theorem weight_measurable {h : ℝ} (hh : 0 < h) (k x : ℝ) : Measurable (weight h k x) :=
  measurable_const.mul ((continuous_heatKernel hh).measurable.comp (measurable_const.sub measurable_id))

/-- Constants do not depend on the chosen point of the compact window. -/
theorem weight_window {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (R k : ℝ) :
    ∃ c B : ℝ, 0 < c ∧ 0 < B ∧ ∀ h ∈ Icc a b, ∀ x : ℝ, |x| ≤ R → ∀ y,
      c * heatKernel (a/2) y ≤ weight h k x y ∧ weight h k x y ≤ B := by
  let g := fun h : ℝ => h ^ (-k) * (√(2*π*h))⁻¹
  have hp (h : ℝ) (hh : h ∈ Icc a b) : 0 < h := ha.trans_le hh.1
  have hg : ContinuousOn g (Icc a b) := by
    intro h hh
    have ht := hp h hh
    apply ContinuousAt.continuousWithinAt
    unfold g
    fun_prop (disch := positivity)
  have hgpos (h : ℝ) (hh : h ∈ Icc a b) : 0 < g h := by
    have ht := hp h hh
    unfold g
    positivity
  obtain ⟨l,hl,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hg
  obtain ⟨r,hr,hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab) hg
  have hl' := hgpos l hl
  refine ⟨g l * exp (-(R^2)/a) * √(2*π*(a/2)),g r,by positivity,hgpos r hr,?_⟩
  intro h hh x hx y
  have ht := hp h hh
  rw [weight,heatKernel,ite_eq_left (by positivity : 0 < a/2),heatKernel,ite_eq_left ht,
    ← mul_assoc (h ^ (-k))]
  change _ ≤ g h * _ ∧ g h * _ ≤ g r
  constructor
  · have he : -(R^2)/a + -(y^2)/(2*(a/2)) ≤ -((x-y)^2)/(2*h) := by
      have hxr := pow_le_pow_left₀ (abs_nonneg x) hx 2
      rw [sq_abs] at hxr
      rw [show 2*(a/2) = a by ring, ← add_div]
      refine le_trans (b := -((x-y)^2)/(2*a)) ?_ ?_
      · field_simp
        nlinarith [sq_nonneg (x+y)]
      · rw [neg_div,neg_div]
        exact neg_le_neg (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
          (mul_le_mul_of_nonneg_left hh.1 (by norm_num)))
    have hs : √(2*π*(a/2)) ≠ 0 := by positivity
    rw [mul_assoc _ (√(2*π*(a/2))), ← mul_assoc (√(2*π*(a/2))), mul_inv_cancel₀ hs,
      one_mul, mul_assoc, ← exp_add]
    exact mul_le_mul (hmin hh) (exp_le_exp.mpr he) (exp_pos _).le (hgpos h hh).le
  · exact (mul_le_of_le_one_right (hgpos h hh).le (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans (hmax hh)

theorem weight_nonneg {h : ℝ} (hh : 0 < h) (k x y : ℝ) : 0 ≤ weight h k x y :=
  mul_nonneg (rpow_nonneg hh.le _) (heatKernel_nonneg _ _)

end

variable {a : ℝ}
theorem anchor_left {Y : Clock.Trajectory} (hy : IsCadlag Y) (ha : 0 < a)
    {n : ℕ} {s : ℝ≥0} (hs : 0 < s) (hle : (s : WithTop ℝ≥0) ≤ floorStop Y a n) :
    1/(n:ℝ) ≤ anchor a (Y.leftLim s) := by
  have : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,hs⟩
  apply ge_of_tendsto (((anchor_continuous ha).tendsto _).comp (hy.tendsto_nhdsLT_leftLim s))
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact le_of_not_gt fun h => hle.not_gt ((floorStop_lt a n s).mpr ⟨r,hr,h⟩)

end Unified.Local18.Cuts

namespace Unified.Local18.Trace
theorem primitive_cont {f : ℝ → ℝ} {t : ℝ≥0}
    (hi : IntegrableOn f (Ioc (0 : ℝ) t) volume) :
    Tendsto (fun r : ℝ≥0 => ∫ s in Ioc (0:ℝ) r, f s) (𝓝[<] t)
      (𝓝 (∫ s in Ioc (0:ℝ) t, f s)) := by
  have h : IntegrableOn f (Icc (0 : ℝ) t) volume := (integrableOn_Icc_iff_integrableOn_Ioc (by finiteness)).mpr hi
  have hx := intervalIntegral.continuousOn_primitive h (t : ℝ)
    (right_mem_Icc.mpr (NNReal.coe_nonneg t))
  apply hx.tendsto.comp
  refine tendsto_nhdsWithin_iff.mpr ⟨(NNReal.continuous_coe.tendsto t).mono_left
    nhdsWithin_le_nhds, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact ⟨NNReal.coe_nonneg r, NNReal.coe_le_coe.mpr (show r < t from hr).le⟩

def noDown (T : ℝ≥0) (f : ℝ≥0 → ℝ) : Prop :=
  ∀ t ≤ T, ∀ c > f t, ∀ᶠ s in 𝓝[<] t, f s < c

open Unified.Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F} {γ h k : ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem integralNoDown {g : Ω → Point → ℝ}
    (hi : IsIntegral D g I) (meas : ∀ w, Measurable (g w)) (hg : ∀ w p, 0 ≤ g w p) (T : ℝ≥0) :
    ∀ᵐ w ∂P, noDown T (fun t => I t w) := by
  let A (n : ℕ) (t : ℝ≥0) (w : Ω) := primitive a (D.N w) (g w) n t
  obtain ⟨j,_,ha⟩ := ucp_subsequence (P:=P) (T:=T) (f:=A) (g:=I) (hi T)
  filter_upwards [ha,D.finite_on_exhaustion] with w hw hf
  intro t ht c hc
  let e := (c - I t w)/4
  have pe : 0 < e := by unfold e; linarith
  have htend : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn,hne⟩ := (hw.and (htend.eventually (gt_mem_nhds pe))).exists
  have hm := meas w
  have fj : D.N w (exhaustion a (j n)).carrier ≠ ∞ := (hf _).ne
  have jp := primitive_jump fj hm t
  have ge : -(1/2:ℝ)^n < ∫ p in (exhaustion a (j n)).carrier ∩ {p : Point | p.1 = t},
      clipMark (j n) (g w p) ∂D.N w :=
    lt_of_lt_of_le (neg_lt_zero.mpr (by positivity))
      (integral_nonneg fun _ => clipMark_nonneg _ (hg w _))
  filter_upwards [jp.eventually (lt_mem_nhds ge),self_mem_nhdsWithin] with s hs hst
  change -(1/2:ℝ)^n < A (j n) t w - A (j n) s w at hs
  have u := (abs_le.mp (hn t ht)).2
  have v := (abs_le.mp (hn s ((show s < t from hst).le.trans ht))).1
  change (1/2:ℝ)^n < (c-I t w)/4 at hne
  linarith

omit [F.IsRightContinuous] in
theorem compensatedNoDown {g : Ω × Point → ℝ}
    (hi : Compensated D g I) (hg : ∀ z, 0 ≤ g z) (T : ℝ≥0) :
    ∀ᵐ w ∂P, noDown T (fun t => I t w) :=
  integralNoDown hi.isIntegral (fun _ => hi.predictable.measurable.comp measurable_prodMk_left)
    (fun w p => hg (w,p)) T

end Unified.Local18.Trace
