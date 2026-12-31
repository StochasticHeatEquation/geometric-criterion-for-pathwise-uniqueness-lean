import Unified.Local19.IntegralBound
import Unified.Local19.DominatedHolomorphic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The same principal logarithm represents both one-axis continuations.
The open integration interval avoids any definition of the kernel at zero. -/

noncomputable section
open MeasureTheory Metric

namespace Unified.Local19

def paramU (x β : ℂ) (s : ℝ) := Complex.exp ((-s : ℝ) * (paramD x β)⁻¹)
def paramK (x β : ℂ) (s : ℝ) :=
  Complex.exp (paramT x β * Complex.log (1 - paramU x β s)) - 1

variable {x β : ℂ} {s : ℝ}

theorem SafeParameters.u_le (h : SafeParameters x β) (hs : 0 < s) :
    ‖paramU x β s‖ ≤ decayBound s := by
  rw [paramU, Complex.norm_exp, Complex.re_ofReal_mul, decayBound, Real.exp_le_exp]
  exact (mul_le_mul_of_nonpos_left h.reciprocal (neg_nonpos.mpr hs.le)).trans_eq (by ring)

theorem SafeParameters.log_margin (h : SafeParameters x β) (hs : 0 < s) :
    0 < 1 - decayBound s ∧ 1 - decayBound s ≤ (1 - paramU x β s).re := by
  rw [Complex.sub_re, Complex.one_re]
  exact ⟨sub_pos.mpr (decayBound_lt hs), by linarith [(Complex.re_le_norm _).trans (h.u_le hs)]⟩

theorem SafeParameters.slit (h : SafeParameters x β) (hs : 0 < s) :
    1 - paramU x β s ∈ Complex.slitPlane := by
  obtain ⟨h0,hle⟩ := h.log_margin hs
  exact Complex.mem_slitPlane_iff.mpr (Or.inl (h0.trans_le hle))

theorem SafeParameters.bound (h : SafeParameters x β) (hs : 0 < s) :
    ‖paramK x β s‖ ≤ paramBound s :=
  complex_majorant hs h.exponent (h.u_le hs)

theorem SafeParameters.cont (h : SafeParameters x β) :
    ContinuousOn (paramK x β) (Set.Ioi 0) := by
  have hU : ContinuousOn (fun r => 1 - paramU x β r) (Set.Ioi 0) := by
    unfold paramU
    fun_prop
  exact (continuousOn_const.mul (hU.clog (fun _ hr => h.slit hr))).cexp.sub continuousOn_const

theorem paramK_real {a y : ℝ} (ha : a ∈ globalX.interval) (hy : y ∈ globalBeta.interval)
    (hs : 0 < s) : paramK a y s = (kernel0 a y s : ℂ) := by
  rw [← kernelC_real (rectangle_bounds ha hy).1 hs]
  simp [paramK, paramT, paramD, paramU, kernelC, decay, div_eq_mul_inv]

theorem paramK_analytic {X Y : ℂ → ℂ} {z : ℂ} (hx : AnalyticAt ℂ X z)
    (hy : AnalyticAt ℂ Y z) (h : SafeParameters (X z) (Y z)) (hs : 0 < s) :
    AnalyticAt ℂ (fun w => paramK (X w) (Y w) s) z := by
  have hd : AnalyticAt ℂ (fun w => paramD (X w) (Y w)) z :=
    (analyticAt_const.sub hy).mul hx
  have ht : AnalyticAt ℂ (fun w => paramT (X w) (Y w)) z :=
    (hd.add hy).sub analyticAt_const
  have hn : paramD (X z) (Y z) ≠ 0 := by
    intro he
    have hp := h.positive
    simp [he] at hp
  have hu : AnalyticAt ℂ (fun w => paramU (X w) (Y w) s) z :=
    (analyticAt_const.mul (hd.inv hn)).cexp
  have h1 : AnalyticAt ℂ (fun w => 1 - paramU (X w) (Y w) s) z := analyticAt_const.sub hu
  exact (ht.mul (h1.clog (h.slit hs))).cexp.sub analyticAt_const

def kernelIntegral (g : ℝ → ℝ) (a y : ℝ) : ℝ :=
  ∫ s in Set.Ioi (0:ℝ), kernel0 a y s * g s

def extension (g : ℝ → ℝ) (X Y : ℂ → ℂ) (z : ℂ) : ℂ :=
  ∫ s in Set.Ioi (0:ℝ), paramK (X z) (Y z) s * (g s : ℂ)

theorem extension_real (g : ℝ → ℝ) {a y : ℝ} (ha : a ∈ globalX.interval)
    (hy : y ∈ globalBeta.interval) :
    (∫ s in Set.Ioi (0:ℝ), paramK a y s * (g s : ℂ)) = (kernelIntegral g a y : ℂ) := by
  rw [kernelIntegral, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  rw [paramK_real ha hy hs, Complex.ofReal_mul]

theorem extension_bound {U : Set ℂ} (ho : IsOpen U) {X Y : ℂ → ℂ}
    (hx : AnalyticOnNhd ℂ X U) (hy : AnalyticOnNhd ℂ Y U)
    (hsafe : ∀ z ∈ U, SafeParameters (X z) (Y z))
    {g : ℝ → ℝ} {M : ℝ} (hg : ContinuousOn g (Set.Ioi 0))
    (hb : ∀ s : ℝ, 0 < s → |g s| ≤ M) :
    AnalyticOnNhd ℂ (extension g X Y) U ∧ ∀ z ∈ U, ‖extension g X Y z‖ ≤ 14*M := by
  let F := fun (z : ℂ) s => paramK (X z) (Y z) s * (g s : ℂ)
  have hm (z) (hz : z ∈ U) : ContinuousOn (F z) (Set.Ioi 0) :=
    (hsafe z hz).cont.mul (Complex.continuous_ofReal.comp_continuousOn hg)
  have h (z) (hz : z ∈ U) (s : ℝ) (hs : 0 < s) : ‖F z s‖ ≤ paramBound s * M := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (hsafe z hz |>.bound hs) (hb s hs) (abs_nonneg _) (paramBound_nonneg hs)
  have hi : IntegrableOn (fun s => paramBound s * M) (Set.Ioi 0) :=
    Integrable.mul_const paramBound_integrable M
  constructor
  · exact dominated_analytic (F := F) ho (fun s hs z hz =>
      (paramK_analytic (hx z hz) (hy z hz) (hsafe z hz) hs).mul analyticAt_const) hm h hi
  · intro z hz
    refine (norm_integral_le_of_norm_le hi ?_).trans_eq ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using h z hz s hs
    · rw [integral_mul_const, paramBound_mass]

theorem transform_discs {g : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ContinuousOn g (Set.Ioi 0)) (hb : ∀ s : ℝ, 0 < s → |g s| ≤ M) :
    ParameterDiscs globalX globalBeta (kernelIntegral g) (24*M) := by
  have hle : 14*M ≤ 24*M := by linarith
  constructor
  · intro y hy a ha
    obtain ⟨hh,hu⟩ := extension_bound (U := ball (a:ℂ) 0.28) (X := id)
      (Y := fun _ => (y:ℂ)) isOpen_ball (fun _ _ => analyticAt_id)
      (fun _ _ => analyticAt_const) (fun _ hz => safe_x ha hy hz) hg hb
    exact ⟨_,hh,fun z hz => (hu z hz).trans hle,fun _ hw _ => extension_real g hw hy⟩
  · intro a ha y hy
    obtain ⟨hh,hu⟩ := extension_bound (U := ball (y:ℂ) 0.8) (X := fun _ => (a:ℂ))
      (Y := id) isOpen_ball (fun _ _ => analyticAt_const)
      (fun _ _ => analyticAt_id) (fun _ hz => safe_beta ha hy hz) hg hb
    exact ⟨_,hh,fun z hz => (hu z hz).trans hle,fun _ hw _ => extension_real g ha hw⟩

end Unified.Local19
