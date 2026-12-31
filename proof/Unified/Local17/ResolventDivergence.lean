import Unified.Local17.ResolventConvergence
import Mathlib.Tactic.FieldSimp

/-!
Positive-resolvent-divergence and its proof (25b7dffd). The drift is a
finite inequality on a nonnegative integral. No resolvent equation, norm
attainment or convergence of the two series is assumed here.
-/

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

noncomputable section
namespace Unified.Local17

variable {E : Type*} [MeasurableSpace E] {P : Kernel E E}
    {V J g h : E → ℝ} {q C l r G D C₀ : ℝ}

omit [MeasurableSpace E] in
theorem summed_drift_lower (hv : ∀ x, 0 < V x) (hG : HasWeightedNorm V g G)
    (hg : ∀ x, 0 ≤ g x) (hD : HasWeightedNorm V h D)
    (hc : 0 < C) (hr : q < r) (hl : r < l) (grow : l / (l-r) ≤ G)
    (summed : ∀ x, (l-q) * g x ≤ l * V x + C * h x) :
    l * (r-q) / (C * (l-r)) ≤ D := by
  have p := sub_pos.mpr (hr.trans hl)
  have gu : G ≤ (l + C * D) / (l-q) := by
    apply hG.2
    rintro _ ⟨x, rfl⟩
    change |g x| / V x ≤ _
    rw [abs_of_nonneg (hg x), le_div_iff₀ p, div_mul_eq_mul_div, div_le_iff₀ (hv x)]
    have hh := mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hD.bound hv x)) hc.le
    linarith [summed x]
  have e := (div_le_div_iff₀ (sub_pos.mpr hl) p).mp (grow.trans gu)
  apply (div_le_iff₀ (mul_pos hc (sub_pos.mpr hl))).mpr
  linarith

theorem sum_drift (lp : 0 < l)
    (iv : ∀ n x, Integrable ((act P)^[n] V) (P x))
    (ij : ∀ n x, Integrable ((act P)^[n] J) (P x))
    (drift : ∀ x, act P V x ≤ q * V x + C * J x)
    (N : ℕ) (x : E) :
    act P (sums P V l N) x ≤ q * sums P V l N x + C * sums P J l N x := by
  have hd (n : ℕ) (y : E) : act P ((act P)^[n] V) y ≤
      q * (act P)^[n] V y + C * (act P)^[n] J y := by
    induction n generalizing y with
    | zero => exact drift y
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      have i1 := (iv n y).const_mul q
      have i2 := (ij n y).const_mul C
      have t := iv (n+1) y
      rw [Function.iterate_succ_apply'] at t
      refine (integral_mono t (i1.add i2) ih).trans_eq ?_
      simp only [Pi.add_apply]
      rw [integral_add i1 i2, integral_const_mul, integral_const_mul]
      rfl
  unfold act sums
  rw [integral_finsetSum _ (f := terms P V l) (fun i _ => (iv i x).const_mul _),
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold terms
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (hd i x) (by positivity : 0 ≤ l⁻¹ ^ i)).trans_eq
    (by unfold act; ring)

theorem positive_resolvent_divergence [Nonempty E]
    (mv : Measurable V) (hv : ∀ x, 0 < V x)
    (mj : Measurable J) (hj : ∀ x, 0 ≤ J x) (bj : ∀ x, J x ≤ C₀ * V x)
    (hq : 0 ≤ q) (hc : 0 < C)
    (drift : ∀ x, (∫⁻ y, ENNReal.ofReal (V y) ∂P x) ≤ ENNReal.ofReal (q * V x + C * J x))
    (rad : Tendsto (fun n : ℕ => weightedNorm V ((act P)^[n] V) ^ ((n : ℝ)⁻¹))
      atTop (𝓝 r)) (hr : q < r) (hl : r < l) :
    WeightedLimit V (sums P J l) (resolvent P J l) ∧
    HasWeightedNorm V (resolvent P J l) (weightedNorm V (resolvent P J l)) ∧
    l * (r-q) / (C * (l-r)) ≤ weightedNorm V (resolvent P J l) := by
  have rp := hq.trans_lt hr
  have lp := rp.trans hl
  have v0 (x) := (hv x).le
  obtain ⟨x₀⟩ := ‹Nonempty E›
  have c0 := nonneg_of_mul_nonneg_left ((hj x₀).trans (bj x₀)) (hv x₀)
  have vi (x) : Integrable V (P x) :=
    (lintegral_ofReal_ne_top_iff_integrable mv.aestronglyMeasurable (ae_of_all _ v0)).mp
      ((drift x).trans_lt ENNReal.ofReal_lt_top).ne
  have pv (x) : act P V x ≤ q * V x + C * J x := by
    unfold act
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ v0) mv.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (drift x)).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hq (v0 x)) (mul_nonneg hc.le (hj x))))
  have step (x) : act P V x ≤ (q + C * C₀) * V x := by
    rw [add_mul, mul_assoc]
    exact (pv x).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left (bj x) hc.le))
  have it := iterate_bound mv v0 (fun _ => le_rfl) vi
    (add_nonneg hq (mul_nonneg hc.le c0)) step
  have iv (n x) := ((it n).2 x).2
  have ij (n x) := (iterate_compare mj hj iv bj n x).2
  have hb (n) : HasWeightedNorm V ((act P)^[n] V) (weightedNorm V ((act P)^[n] V)) := by
    apply isLUB_ciSup
    refine ⟨(q + C * C₀) ^ n, ?_⟩
    rintro _ ⟨x, rfl⟩
    have b := ((it n).2 x).1
    exact (div_le_iff₀ (hv x)).mpr ((abs_of_nonneg b.1).le.trans b.2)
  obtain ⟨th, hn⟩ := resolvent_convergence hv hj c0
    (fun n x => (iterate_compare mj hj iv bj n x).1) hb rad rp.le hl
  refine ⟨th, hn, ?_⟩
  obtain ⟨tg, gn⟩ := resolvent_convergence (J := V) hv v0 zero_le_one
    (fun n x => (one_mul _).symm.le) hb rad rp.le hl
  let g := resolvent P V l
  let G := weightedNorm V g
  have pt := tg.pointwise hv
  have vg (x) : V x ≤ g x := by
    simpa only [sums, Finset.range_one, Finset.sum_singleton, terms, pow_zero,
      Function.iterate_zero_apply, one_mul] using (sums_bounds v0 lp pt 1 x).2
  have gp (x) := (v0 x).trans (vg x)
  have mg : Measurable g :=
    measurable_of_tendsto_metrizable (fun n => measurable_sums mv n) (tendsto_pi_nhds.mpr pt)
  have gb (x) : g x ≤ G * V x := (le_abs_self _).trans (gn.bound hv x)
  have ig (x) : Integrable g (P x) := ((vi x).const_mul G).mono_nonneg
    mg.aestronglyMeasurable (ae_of_all _ gp) (ae_of_all _ gb)
  have lim (x) : Tendsto (fun n => act P (sums P V l n) x) atTop (𝓝 (act P g x)) := by
    apply tendsto_integral_of_dominated_convergence (F := sums P V l) g
      (fun n => (measurable_sums mv n).aestronglyMeasurable) (ig x)
    · intro n
      refine ae_of_all _ fun y => ?_
      obtain ⟨lo, up⟩ := sums_bounds v0 lp pt n y
      exact (Real.norm_of_nonneg lo).le.trans up
    · exact ae_of_all _ pt
  have eq (x) : act P g x = l * (g x - V x) := by
    have e : g x = V x + l⁻¹ * act P g x :=
      tendsto_nhds_unique ((pt x).comp (tendsto_add_atTop_nat 1))
        ((tendsto_const_nhds.add ((lim x).const_mul l⁻¹)).congr
          fun n => (sums_succ iv l n x).symm)
    exact (congrArg (fun a => l * (a - V x)) e).trans
      (by simp only [add_sub_cancel_left, mul_inv_cancel_left₀ lp.ne']) |>.symm
  have grow := positive_resolvent_growth mv hv mg vg gn rad hl (fun x => by
    rw [← ofReal_integral_eq_lintegral_ofReal (ig x) (ae_of_all _ gp), ← eq x]
    rfl)
  apply summed_drift_lower hv gn gp hn hc hr hl grow
  intro x
  have s := le_of_tendsto_of_tendsto (lim x)
    (((pt x).const_mul q).add (((th.pointwise hv) x).const_mul C))
    (.of_forall fun n => sum_drift lp iv ij pv n x)
  rw [eq x] at s
  change l * (g x - V x) ≤ q * g x + C * resolvent P J l x at s
  change (l - q) * g x ≤ _
  linarith

/-- The quantitative lower bound supplies the divergence needed by
`extracted_resolvent_eigen` for any sequence approaching r from above. -/
theorem norm_tendsto_atTop {L H : ℕ → ℝ} (hr : 0 < r) (hq : q < r) (hc : 0 < C)
    (hl : ∀ n, r < L n) (tl : Tendsto L atTop (𝓝 r))
    (low : ∀ n, L n * (r-q) / (C * (L n-r)) ≤ H n) :
    Tendsto H atTop atTop := by
  have t : Tendsto (fun n => C * (L n-r)) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, .of_forall (fun n => mul_pos hc (sub_pos.mpr (hl n)))⟩
    simpa only [sub_self, mul_zero] using (tl.sub_const r).const_mul C
  have a := (tl.mul_const (r-q)).pos_mul_atTop (mul_pos hr (sub_pos.mpr hq))
    (tendsto_inv_nhdsGT_zero.comp t)
  refine tendsto_atTop_mono ?_ a
  intro n
  simpa only [Function.comp_apply, div_eq_mul_inv] using low n

end Unified.Local17
