import Unified.Local19.AmplitudeGeometry
import Unified.Local19.RealMoments
import Unified.Local19.ParameterTable

/-! Positive amplitude panels for the same degree-19 transform and table. -/

noncomputable section
open Real MeasureTheory Metric Finset

namespace Unified.Local19

def ampNumerator (c : Fin 20 → ℝ) (z : ℂ) (s : ℝ) :=
  ∑ i, (c i : ℂ) * ((z * (exp s : ℂ)) ^ i.val * (1 - z) ^ (19 - i.val) *
    (Nat.choose 19 i.val : ℂ))

def ampSum (c : Fin 20 → ℝ) (z : ℂ) (s : ℝ) :=
  ampNumerator c z s / ampDen z s ^ 25

variable {z : ℂ} {K s x β M : ℝ} (c : Fin 20 → ℝ)

theorem ampSum_real (v s : ℝ) :
    ampSum c v s = ((∑ i, c i * shifted v i s : ℝ) : ℂ) := by
  simp [ampSum, ampNumerator, ampDen, shifted, sum_div, ← mul_div_assoc]

set_option maxHeartbeats 800000 in
theorem ampSum_analytic (hz : AmpRegion z K) (hs : 0 < s) :
    AnalyticAt ℂ (fun w => ampSum c w s) z := by
  have hd : AnalyticAt ℂ (fun w => ampDen w s) z :=
    (analyticAt_const.sub analyticAt_id).add (analyticAt_id.mul analyticAt_const)
  have hn : AnalyticAt ℂ (fun w => ampNumerator c w s) z := by
    unfold ampNumerator
    refine Finset.analyticAt_fun_sum _ fun i _ => ?_
    exact analyticAt_const.mul ((((analyticAt_id.mul analyticAt_const).pow i.val).mul
      ((analyticAt_const.sub analyticAt_id).pow (19-i.val))).mul analyticAt_const)
  exact hn.div (hd.pow 25) (pow_ne_zero _ (hz.den_ne hs))

set_option maxHeartbeats 800000 in
theorem ampSum_cont (hz : AmpRegion z K) :
    ContinuousOn (ampSum c z) (Set.Ioi 0) := by
  have hd : Continuous (ampDen z) := by unfold ampDen; fun_prop
  have hn : Continuous (ampNumerator c z) := by
    unfold ampNumerator
    refine continuous_finsetSum _ fun i _ => ?_
    fun_prop
  exact hn.continuousOn.div (hd.pow 25).continuousOn
    (fun s hs => pow_ne_zero 25 (hz.den_ne hs))

theorem ampSum_bound (hc : ∀ i, |c i| ≤ M) (hz : AmpRegion z K) (hs : 0 < s) :
    ‖ampSum c z s‖ ≤ K^19 * M := by
  have hm := (abs_nonneg _).trans (hc 0)
  have hk : 0 ≤ K := le_trans (by positivity) hz.base
  obtain ⟨hd,hr⟩ := hz.ratio hs
  let a := ‖1-z‖
  let b := ‖z * (exp s : ℂ)‖
  have ha : 0 ≤ a := norm_nonneg _
  have hb : 0 ≤ b := norm_nonneg _
  rw [ampSum, ampNumerator, norm_div, norm_pow, div_le_iff₀ (pow_pos (zero_lt_one.trans_le hd) _)]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ M * ∑ i : Fin 20, b ^ i.val * a ^ (19-i.val) * (Nat.choose 19 i.val : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, norm_pow,
        norm_pow, Complex.norm_natCast]
      exact mul_le_mul_of_nonneg_right (hc i) (by positivity)
    _ = M * (b+a)^19 := by
      rw [Fin.sum_univ_eq_sum_range (fun i => b ^ i * a ^ (19-i) * (Nat.choose 19 i : ℝ)),
        ← add_pow]
    _ ≤ M * (K * ‖ampDen z s‖)^19 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (add_nonneg hb ha) hr _) hm
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc, mul_comm M]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hd (by decide)) (by positivity)

/-- Transfer a uniform amplitude bound through the real kernel integral.
Keep the numerator abstract here so the integral proof does not reduce
the finite sum, its powers or the denominator. -/
theorem integral_disc {I : Set ℝ} {r A : ℝ} (hx : x ∈ globalX.interval)
    (hy : β ∈ globalBeta.interval) (hA : 0 ≤ A)
    (G : ℂ → ℝ → ℂ) (g : ℝ → ℝ → ℝ) (he : ∀ v s : ℝ, G v s = (g v s : ℂ))
    (ha : ∀ u ∈ I, ∀ z ∈ ball (u:ℂ) r, ∀ s : ℝ, 0 < s →
      AnalyticAt ℂ (fun w => G w s) z)
    (hm : ∀ u ∈ I, ∀ z ∈ ball (u:ℂ) r, ContinuousOn (G z) (Set.Ioi 0))
    (hn : ∀ u ∈ I, ∀ z ∈ ball (u:ℂ) r, ∀ s : ℝ, 0 < s → ‖G z s‖ ≤ A) :
    DiscBound I (fun v => ∫ s in Set.Ioi (0:ℝ), kernel0 x β s * g v s) r A := by
  intro u hu
  let F := fun (z : ℂ) (s : ℝ) => (kernel0 x β s : ℂ) * G z s
  let B := fun s => |kernel0 x β s| * A
  have hb (z) (hz : z ∈ ball (u:ℂ) r) (s : ℝ) (hs : 0 < s) : ‖F z s‖ ≤ B s := by
    unfold F
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hn u hu z hz s hs) (abs_nonneg _)
  obtain ⟨hi,ht⟩ := cert_kernel_mass hx hy
  have hi' : IntegrableOn B (Set.Ioi 0) := Integrable.mul_const hi A
  have h1 (s : ℝ) (hs : 0 < s) : AnalyticOnNhd ℂ (fun z => F z s) (ball (u:ℂ) r) :=
    fun z hz => analyticAt_const.mul (ha u hu z hz s hs)
  have h2 (z) (hz : z ∈ ball (u:ℂ) r) : ContinuousOn (F z) (Set.Ioi 0) :=
    (Complex.continuous_ofReal.comp_continuousOn (kernel0_cont hx hy)).mul (hm u hu z hz)
  refine ⟨fun z => ∫ s in Set.Ioi (0:ℝ), F z s,
    dominated_analytic (F := F) isOpen_ball h1 h2 hb hi', ?_, ?_⟩
  · intro z hz
    have hle : ∀ᵐ s ∂volume.restrict (Set.Ioi (0:ℝ)), ‖F z s‖ ≤ B s := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs using hb z hz s hs
    refine (norm_integral_le_of_norm_le hi' hle).trans ?_
    unfold B
    rw [integral_mul_const]
    exact mul_le_of_le_one_left hA ht.le
  · intro v _ _
    rw [← integral_complex_ofReal]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s => by
      simp only [F, he, Complex.ofReal_mul]

theorem amp_disc {V : Panel} {r : ℝ} (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval)
    (hc : ∀ i, |c i| ≤ M) (hk : 0 ≤ K)
    (h : ∀ u ∈ V.interval, ∀ z ∈ ball (u : ℂ) r, AmpRegion z K) :
    DiscBound V.interval (polyTransform c x β) r (K^19 * M) := by
  have hm := (abs_nonneg _).trans (hc 0)
  exact integral_disc (I := V.interval) (r := r) hx hy (mul_nonneg (pow_nonneg hk 19) hm)
    (ampSum c) (fun v s => ∑ i, c i * shifted v i s) (ampSum_real c)
    (fun u hu z hz _ hs => ampSum_analytic c (h u hu z hz) hs)
    (fun u hu z hz => ampSum_cont c (h u hu z hz))
    (fun u hu z hz _ hs => ampSum_bound c hc (h u hu z hz) hs)

theorem polyTransform_amplitude (r : Fin 55) (hc : ∀ i, |c i| ≤ M)
    (hx : x ∈ globalX.interval) (hy : β ∈ globalBeta.interval) :
    AmplitudeDiscs (positivePanel r) (polyTransform c x β) M := by
  rcases amp_panel r with ⟨hl,hw,h⟩ | ⟨hw,h⟩
  · exact Or.inl ⟨hl,hw,amp_disc c hx hy hc (by norm_num) h⟩
  · exact Or.inr ⟨hw,amp_disc c hx hy hc (by norm_num) h⟩

set_option maxRecDepth 8192

def Legendre19.fullTransform (L : Legendre19) {T : TestedTable}
    (a : L.rule.Assembly amplitudeNode T) (r : Fin 55) (hc : ∀ i, |c i| ≤ M) :
    Transform (L.table a) r (positivePanel r) rfl M :=
  L.transform a r c hc (fun _ hx _ hy => polyTransform_amplitude c r hc hx hy)

end Unified.Local19
