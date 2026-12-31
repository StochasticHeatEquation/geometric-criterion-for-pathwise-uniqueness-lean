import SHEUnified.R1.PaperKernel
import CertBernsteinV2
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! The polynomial transform uses the ordinary, previously verified kernel
on the whole rectangle. The upper Gaussian edge is included. -/
noncomputable section
open MeasureTheory Set Polynomial
namespace Unified.QuantZoom

def k₀ : ℝ := Real.sqrt (3/2) - 1/2
def x₀ (k : ℝ) := 1 / (2*k+1)
def β (j : ℝ) := j - 1
def d (j k : ℝ) := (2-β j) * x₀ k
def shapeC (j k : ℝ) := d j k / (1 - β j)
def σ (k : ℝ) := if x₀ k ≤ 2/5 then 1-k else 9*k-13/2

structure Regime (α j k : ℝ) : Prop where
  alpha : 1 < α
  top : α ≤ 2
  jlo : 1 ≤ j
  jhi : j < 3*(α-1)/2
  scale : k = (3-α) / (2*(α-j))
  lo : k₀ ≤ k
  hi : k < 1

variable {α j k v s : ℝ}

theorem root_lower : (1.22474:ℝ) ≤ Real.sqrt (3/2) := by
  by_contra! h
  have m := mul_pos (sub_pos.mpr h) (show 0 < 1.22474 + Real.sqrt (3/2) by positivity)
  nlinarith only [m,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]

theorem Regime.kpos (h : Regime α j k) : 0 < k := by
  have g := h.lo
  unfold k₀ at g
  linarith [root_lower]

theorem Regime.xrange (h : Regime α j k) : x₀ k ∈ Local19.globalX.interval := by
  have hp : 0 < 2*k+1 := by linarith [h.kpos]
  have g := h.lo
  unfold k₀ at g
  change 1/3 ≤ 1 / (2*k+1) ∧ 1 / (2*k+1) ≤ 1633/4000
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [h.hi]),
    (div_le_iff₀ hp).mpr (by linarith [root_lower])⟩

theorem Regime.brange (h : Regime α j k) : β j ∈ Local19.globalBeta.interval := by
  change 0 ≤ j-1 ∧ j-1 ≤ 1/2
  constructor <;> linarith [h.jlo,h.jhi,h.top]

theorem Regime.bgap (h : Regime α j k) : 0 < 1 - β j ∧ 1 - β j ≤ 1 := by
  unfold β
  constructor <;> linarith [h.jlo,h.jhi,h.top]

theorem Regime.d_eq (h : Regime α j k) : d j k = α-j := by
  have hd : 0 < α-j := by linarith [h.jhi,h.top]
  have hk := (eq_div_iff (show 2*(α-j) ≠ 0 by positivity)).mp h.scale
  have hp : 0 < 2*k+1 := by linarith [h.kpos]
  rw [d,x₀,β,← mul_div_assoc,mul_one]
  exact (div_eq_iff hp.ne').mpr (by linarith only [hk])

theorem Regime.dpos (h : Regime α j k) : 0 < d j k := by
  rw [h.d_eq]
  linarith [h.jhi,h.top]

theorem Regime.cpos (h : Regime α j k) : 0 < shapeC j k := div_pos h.dpos h.bgap.1

theorem switch_iff (hk : 0 < k) : x₀ k ≤ 2/5 ↔ 3/4 ≤ k := by
  rw [x₀,div_le_iff₀ (by positivity : 0 < 2*k+1)]
  constructor <;> intro h <;> linarith

theorem σ_upper (hk : 3/4 ≤ k) : σ k = 1-k :=
  ite_eq_left ((switch_iff (by linarith : 0 < k)).mpr hk)

theorem σ_lower (hp : 0 < k) (hk : k ≤ 3/4) : σ k = 9*k-13/2 := by
  rcases hk.eq_or_lt with e|e
  · rw [e,σ_upper le_rfl]
    norm_num
  exact ite_eq_right (mt (switch_iff hp).mp (not_le.mpr e))

theorem Regime.σlt (h : Regime α j k) : σ k < 1 := by
  rcases le_total (3/4:ℝ) k with t|t
  · rw [σ_upper t]
    linarith
  rw [σ_lower h.kpos t]
  linarith

theorem kernel_paper (h : Regime α j k) (hs : 0 < s) :
    Local19.kernel0 (x₀ k) (β j) s =
      (1 - Real.exp (-s / d j k)) ^ (-(1-(α-1))) - 1 := by
  rw [← SHEUnified.R1.paper_kernel_eq h.xrange h.brange hs]
  change (1 - Real.exp (-s / d j k)) ^ (-(1-(d j k+β j))) - 1 = _
  rw [show d j k + β j = α-1 by rw [h.d_eq,β]; ring]

def diffP (P : ℝ[X]) : ℝ[X] := X * (1-X) * P.derivative - 6 * X * P

def den (v s : ℝ) := 1 - v + v * Real.exp s
def shifted (P : ℝ[X]) (v s : ℝ) :=
  ((den v s)^6)⁻¹ * P.eval (v * Real.exp s / den v s)
def term (j k : ℝ) (P : ℝ[X]) (v s : ℝ) :=
  Local19.kernel0 (x₀ k) (β j) s * shifted (diffP P) v s
def R (j k : ℝ) (P : ℝ[X]) (v : ℝ) :=
  P.eval v - ∫ s in Ioi (0:ℝ), term j k P v s

private theorem den_ge (hv : v ∈ Icc (0:ℝ) 1) (hs : 0 < s) : 1 ≤ den v s := by
  unfold den
  linarith [mul_le_mul_of_nonneg_left (Real.one_le_exp_iff.mpr hs.le) hv.1]

private theorem shift_bound (P : ℝ[X]) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ v ∈ Icc (0:ℝ) 1, ∀ s : ℝ, 0 < s → |shifted P v s| ≤ M := by
  obtain ⟨u,_,m⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0:ℝ) ≤ 1 from zero_le_one)) P.continuous.abs.continuousOn
  refine ⟨|P.eval u|,abs_nonneg _,?_⟩
  intro v hv s hs
  have dg := den_ge hv hs
  have dp := zero_lt_one.trans_le dg
  have mem : v * Real.exp s / den v s ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (mul_nonneg hv.1 (Real.exp_pos _).le) dp.le,
      (div_le_one dp).mpr (by unfold den; linarith [hv.2])⟩
  rw [shifted,abs_mul,abs_of_pos (by positivity : 0 < ((den v s)^6)⁻¹)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (inv_le_one_of_one_le₀ (one_le_pow₀ dg))).trans
    (m mem)

theorem diffP_eval (P : ℝ[X]) (v : ℝ) :
    (diffP P).eval v = CertBernstein.D (fun x => P.eval x) v := by
  have he : deriv (fun y => P.eval y) v = P.derivative.eval v := (P.hasDerivAt v).deriv
  simp [diffP,CertBernstein.D,he]

theorem shifted_eq (P : ℝ[X]) (v s : ℝ) :
    shifted P v s = CertBernstein.shift (fun x => P.eval x) v s := by
  change ((den v s)^6)⁻¹ * P.eval (v * Real.exp s / den v s) =
    P.eval (v * Real.exp s / den v s) / den v s ^ 6
  rw [div_eq_mul_inv _ (den v s ^ 6),mul_comm]

theorem R_actual (h : Regime α j k) (P : ℝ[X]) (v : ℝ) :
    R j k P v = CertBernstein.R (α-1) (α-j) (fun y => P.eval y) v := by
  unfold R CertBernstein.R
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioi
  intro s hs
  rw [term,kernel_paper h hs,h.d_eq,shifted_eq]
  have e : (fun x => (diffP P).eval x) = CertBernstein.D (fun x => P.eval x) :=
    funext (diffP_eval P)
  simp only [e,CertBernstein.kernel,CertBernstein.base,neg_div,
    show -(1-(α-1)) = α-1-1 by ring]

private theorem term_meas (h : Regime α j k) (P : ℝ[X]) (hv : v ∈ Icc (0:ℝ) 1) :
    AEStronglyMeasurable (term j k P v) (volume.restrict (Ioi (0:ℝ))) := by
  have cs : Continuous (shifted (diffP P) v) := by
    rw [show shifted (diffP P) v =
        CertBernstein.shift (fun x => (diffP P).eval x) v by exact funext (shifted_eq _ _)]
    exact CertBernstein.shift_cont hv (diffP P).continuous
  exact ((Local19.kernel0_cont h.xrange h.brange).mul cs.continuousOn).aestronglyMeasurable
    measurableSet_Ioi

private theorem term_majorant (h : Regime α j k) (P : ℝ[X]) :
    ∃ b : ℝ → ℝ, IntegrableOn b (Ioi 0) ∧
      ∀ v ∈ Icc (0:ℝ) 1, ∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), ‖term j k P v s‖ ≤ b s := by
  obtain ⟨M,_,hm⟩ := shift_bound (diffP P)
  refine ⟨_,(Local19.cert_kernel_mass h.xrange h.brange).1.integrable.mul_const M,?_⟩
  intro v hv
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [term,Real.norm_eq_abs,abs_mul]
  exact mul_le_mul_of_nonneg_left (hm v hv s hs) (abs_nonneg _)

theorem R_cont (h : Regime α j k) (P : ℝ[X]) :
    ContinuousOn (R j k P) (Icc 0 1) := by
  obtain ⟨b,i,bound⟩ := term_majorant h P
  unfold R
  refine P.continuous.continuousOn.sub ?_
  apply continuousOn_iff_continuous_domRestrict.mpr
  refine continuous_of_dominated
    (F := fun v : Icc (0:ℝ) 1 => term j k P v.val)
    (fun v => term_meas h P v.property) (fun v => bound _ v.property) i ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have dn : Continuous (fun v : Icc (0:ℝ) 1 => den v.val s) := by unfold den; fun_prop
  have nz (v : Icc (0:ℝ) 1) : den v.val s ≠ 0 := (zero_lt_one.trans_le (den_ge v.property hs)).ne'
  exact continuous_const.mul (((dn.pow 6).inv₀ (fun v => pow_ne_zero _ (nz v))).mul
    ((diffP P).continuous.comp ((continuous_subtypeVal.mul continuous_const).div dn nz)))

theorem R_add (h : Regime α j k) (P Q : ℝ[X]) (hv : v ∈ Icc (0:ℝ) 1) :
    R j k (P+Q) v = R j k P v + R j k Q v := by
  have it (B : ℝ[X]) : IntegrableOn (term j k B v) (Ioi 0) := by
    obtain ⟨b,i,bound⟩ := term_majorant h B
    exact i.integrable.mono' (term_meas h B hv) (bound v hv)
  have dp : diffP (P+Q) = diffP P + diffP Q := by
    simp only [diffP,map_add]
    ring
  have e : term j k (P+Q) v = fun s => term j k P v s + term j k Q v s := by
    funext s
    simp only [term,shifted,dp,Polynomial.eval_add]
    ring
  simp only [R,e,integral_add (it P) (it Q),Polynomial.eval_add]
  ring

end Unified.QuantZoom
