import L13Physical
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/- A delayed mean converges even if the mesh points always lie in
   exceptional time sections of the original measurable coefficient. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
namespace OrderChain.Delayed
set_option maxHeartbeats 600000

def average (f : ℝ → ℝ) (s d : ℝ) := (∫ t in Ioc (s-d) s, f t) / d

lemma bounded {f : ℝ → ℝ} {L : ℝ} (hb : ∀ y, |f y| ≤ L) (s d : ℝ) (hd : 0 ≤ d) :
    |average f s d| ≤ L := by
  rcases eq_or_lt_of_le hd with h|h
  · have hL := (abs_nonneg _).trans (hb 0)
    simpa [average,← h] using hL
  rw [average,abs_div,abs_of_pos h,div_le_iff₀ h,← Real.norm_eq_abs]
  have hu := norm_setIntegral_le_of_norm_le_const (μ:=volume) (s:=Ioc (s-d) s) (f:=f) (C:=L)
    measure_Ioc_lt_top (fun x _ => by rw [Real.norm_eq_abs]; exact hb x)
  rw [Real.volume_real_Ioc,sub_sub_cancel,max_eq_left hd] at hu
  exact hu

lemma approach {r : ℝ} {s d : ℕ → ℝ} (hd : Tendsto d atTop (𝓝 0))
    (hs : ∀ n, |s n - r| ≤ d n) : Tendsto s atTop (𝓝 r) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact squeeze_zero (fun n => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact hs n) hd

theorem at_point {f : ℝ → ℝ} {r : ℝ} {s d : ℕ → ℝ} (hl : LocallyIntegrable f volume)
    (ha : HasDerivAt (fun x => ∫ t in (0:ℝ)..x, f t) (f r) r)
    (hd : Tendsto d atTop (𝓝 0)) (hp : ∀ n, 0 < d n) (hs : ∀ n, |s n-r| ≤ d n) :
    Tendsto (fun n => average f (s n) (d n)) atTop (𝓝 (f r)) := by
  let F := fun x => ∫ t in (0:ℝ)..x, f t
  let E := fun x => F x - F r - (x-r)*f r
  have hi (b : ℝ) : IntervalIntegrable f volume 0 b :=
    intervalIntegrable_iff.mpr <|
      (hl.integrableOn_isCompact isCompact_uIcc).mono_set uIoc_subset_uIcc
  have ht := approach hd hs
  have ht' := ht.sub hd
  rw [sub_zero] at ht'
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have h0 : 0 < ε/4 := by positivity
  have he : ∀ᶠ x in 𝓝 r, |E x| ≤ ε/4 * |x-r| := (hasDerivAt_iff_isLittleO.mp ha).def h0
  filter_upwards [ht.eventually he,ht'.eventually he] with n hn hn'
  have h1 := hp n
  have h2 : |s n - d n - r| ≤ 2 * d n := by
    rw [sub_right_comm]
    refine (abs_sub _ _).trans ?_
    rw [abs_of_pos h1]
    exact (add_le_add_left (hs n) _).trans (by ring_nf; exact le_rfl)
  have heq : average f (s n) (d n) - f r = (E (s n) - E (s n-d n)) / d n := by
    rw [average,← intervalIntegral.integral_of_le (sub_le_self _ h1.le),
      ← intervalIntegral.integral_interval_sub_left (hi (s n)) (hi (s n-d n))]
    unfold E F
    field_simp
    ring
  rw [Real.dist_eq,heq,abs_div,abs_of_pos h1,div_lt_iff₀ h1]
  refine (abs_sub _ _).trans_lt ?_
  refine (add_le_add (hn.trans (mul_le_mul_of_nonneg_left (hs n) h0.le))
    (hn'.trans (mul_le_mul_of_nonneg_left h2 h0.le))).trans_lt ?_
  nlinarith [mul_pos hε h1]

theorem almost {f : ℝ → ℝ} {L : ℝ} (hm : Measurable f) (hb : ∀ y, |f y| ≤ L) :
    ∀ᵐ r ∂volume, ∀ (s d : ℕ → ℝ), Tendsto d atTop (𝓝 0) → (∀ n, 0 < d n) →
      (∀ n, |s n-r| ≤ d n) → Tendsto (fun n => average f (s n) (d n)) atTop (𝓝 (f r)) := by
  have hl : LocallyIntegrable f volume :=
    (locallyIntegrable_const L).mono hm.aestronglyMeasurable (ae_of_all _ fun t =>
      (hb t).trans (le_abs_self _))
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hl] with r hr s d
  exact at_point hl (hr 0)

end OrderChain.Delayed
#check OrderChain.Delayed.almost
#print axioms OrderChain.Delayed.almost
