/- Isolated replay of 0fab9adc:unified-paper/lean-closed-lemmas-prework/SHEClosed/Conditional/AveragedIdentity.lean. -/
module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Conditional averaged-identity, r1986. It suffices to use intervals (0,q)
for positive rational q, each inside some positive integer horizon. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology

namespace G17Closed.Conditional

noncomputable section

/-- Rational primitives identify locally integrable paths almost everywhere. -/
theorem rational_primitive_eq {f g : ℝ → ℝ}
    (hf : ∀ N : ℕ, IntervalIntegrable f volume 0 N)
    (hg : ∀ N : ℕ, IntervalIntegrable g volume 0 N)
    (he : ∀ q : ℚ, 0 < (q : ℝ) →
      (∫ t in (0 : ℝ)..q, f t) = ∫ t in (0 : ℝ)..q, g t) :
    f =ᵐ[volume.restrict (Ioi 0)] g := by
  have h (N : ℕ) : ∀ᵐ t : ℝ, t ∈ Ioo (0 : ℝ) N → f t = g t := by
    have hn : (0 : ℝ) ≤ N := by positivity
    have hsub : Ioo (0 : ℝ) N ⊆ uIcc 0 N := by
      rw [uIcc_of_le hn]
      exact Ioo_subset_Icc_self
    have hc := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff').mp (hf N))
    have hd := intervalIntegral.continuousOn_primitive_interval
      ((intervalIntegrable_iff').mp (hg N))
    have hall : ∀ x ∈ Ioo (0 : ℝ) N,
        (∫ t in (0 : ℝ)..x, f t) = ∫ t in (0 : ℝ)..x, g t := by
      intro x hx
      by_contra hne
      have hx' := isOpen_Ioo.mem_nhds hx
      have hne' := ((hc.continuousAt (mem_of_superset hx' hsub)).sub
        (hd.continuousAt (mem_of_superset hx' hsub))).eventually_ne (sub_ne_zero.mpr hne)
      obtain ⟨s, hs, ho, hxs⟩ := mem_nhds_iff.mp (inter_mem hx' hne')
      obtain ⟨q, hq⟩ := Rat.denseRange_cast.exists_mem_open ho ⟨x, hxs⟩
      exact (hs hq).2 (sub_eq_zero.mpr (he q (hs hq).1.1))
    filter_upwards [(hf N).ae_hasDerivAt_integral, (hg N).ae_hasDerivAt_integral] with t h₁ h₂ ht
    exact (h₁ (hsub ht) 0 left_mem_uIcc).unique
      ((h₂ (hsub ht) 0 left_mem_uIcc).congr_of_eventuallyEq
        ((isOpen_Ioo.eventually_mem ht).mono hall))
  apply (ae_restrict_iff' measurableSet_Ioi).mpr
  filter_upwards [ae_all_iff.mpr h] with t ht ht'
  obtain ⟨N,hN⟩ := exists_nat_gt t
  exact ht N ⟨ht', hN⟩

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {Ω' : Type*} [MeasurableSpace Ω']
    {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {Q : Measure Ω'} [IsProbabilityMeasure Q]

/-- A law limit of almost surely deterministic quantities. -/
theorem ae_const_of_law {X : ∀ n, Ω n → ℝ} {Z : Ω' → ℝ} {c : ℕ → ℝ} {a : ℝ}
    (hl : TendstoInDistribution X atTop Z P Q)
    (hx : ∀ n, ∀ᵐ ω ∂P n, X n ω = c n) (hc : Tendsto c atTop (𝓝 a)) :
    ∀ᵐ ω ∂Q, Z ω = a := by
  have ht : TendstoInDistribution (fun n (_ : Ω n) => c n) atTop
      (fun _ : Ω' => a) P Q := by
    apply (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
      (fun _ => aemeasurable_const) aemeasurable_const).mpr
    intro f
    simpa [Function.comp_def] using (f.continuous.tendsto a).comp hc
  have he := tendstoInDistribution_unique _ (hl.congr (Y := fun n _ => c n) hx
    (Filter.EventuallyEq.rfl : Z =ᵐ[Q] Z)) ht
  apply ae_of_ae_map (p := fun y => y = a) hl.aemeasurable_limit
  rw [he, Measure.map_const, measure_univ, one_smul]
  simp

/-- For a fixed spatial test f, M is its stochastic integral process; J q is
the stochastic integral with the additional multiplier (q-s)₊ on a horizon
larger than q. The relation between these two integrals is the local
stochastic integration-by-parts input. -/
def TimeIBP {W : Type*} [MeasurableSpace W] (R : Measure W)
    (M : W → ℝ → ℝ) (J : ℚ → W → ℝ) : Prop :=
  (∀ᵐ ω ∂R, ∀ N : ℕ, IntervalIntegrable (M ω) volume 0 N) ∧
  ∀ q : ℚ, 0 < (q : ℝ) → ∀ᵐ ω ∂R, (∫ t in (0 : ℝ)..q, M ω t) = J q ω

variable {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace (E × ℝ)]

/-- The projection of approximating-integral needed here. The index n already
runs through the convergent subsequence. The spatial test is fixed. -/
def RampLaws (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Q : Measure Ω') [IsProbabilityMeasure Q] (X : ∀ n, Ω n → E) (Z : Ω' → E)
    (Jn : ∀ n, ℚ → Ω n → ℝ) (J : ℚ → Ω' → ℝ) : Prop :=
  ∀ q : ℚ, 0 < (q : ℝ) → TendstoInDistribution
    (fun n ω => (X n ω, Jn n q ω)) atTop (fun ω => (Z ω, J q ω)) P Q

/-- Pairing with f after subtracting the time-integrated Laplacian drift.
The two input coordinates are evaluations on f and its second derivative. -/
def driftResidual (pair lap : E → ℝ → ℝ) (e : E) (t : ℝ) :=
  pair e t - (1 / 2 : ℝ) * ∫ s in (0 : ℝ)..t, lap e s

private theorem integral_time_ibp {W : Type*} [MeasurableSpace W] {R : Measure W}
    {M : W → ℝ → ℝ} {J : ℚ → W → ℝ} (hibp : TimeIBP R M J)
    (m : ℝ) (q : ℚ) (hq : 0 < (q : ℝ)) :
    ∀ᵐ ω ∂R, (∫ t in (0 : ℝ)..q, m + M ω t) = q * m + J q ω := by
  filter_upwards [hibp.1, hibp.2 q hq] with ω hM hJ
  obtain ⟨N,hN⟩ := exists_nat_gt (q : ℝ)
  have hi : IntervalIntegrable (M ω) volume 0 q := (hM N).mono_set (by
    rw [uIcc_of_le hq.le, uIcc_of_le (hq.trans hN).le]
    exact Icc_subset_Icc le_rfl hN.le)
  rw [intervalIntegral.integral_add intervalIntegrable_const hi, hJ,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Conditional averaged identity for each fixed test, including the constant
test (take lap = 0). E may include the joint noise coordinates. Only the
integrated residual must be continuous, not point evaluation of a density. -/
theorem averaged_identity
    (X : ∀ n, Ω n → E) (Z : Ω' → E) (pair lap : E → ℝ → ℝ)
    (Mn : ∀ n, Ω n → ℝ → ℝ) (M : Ω' → ℝ → ℝ)
    (Jn : ∀ n, ℚ → Ω n → ℝ) (J : ℚ → Ω' → ℝ)
    {mn : ℕ → ℝ} {m : ℝ} (hm : Tendsto mn atTop (𝓝 m))
    (hpre : ∀ n, ∀ᵐ ω ∂P n, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      pair (X n ω) t = mn n + (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, lap (X n ω) s) + Mn n ω t)
    (hc : ∀ q : ℚ, 0 < (q : ℝ) →
      Continuous (fun e => ∫ t in (0 : ℝ)..q, driftResidual pair lap e t))
    (hi : ∀ᵐ ω ∂Q, ∀ N : ℕ, IntervalIntegrable (driftResidual pair lap (Z ω)) volume 0 N)
    (hn : ∀ n, TimeIBP (P n) (Mn n) (Jn n)) (hb : TimeIBP Q M J)
    (hl : RampLaws P Q X Z Jn J) :
    ∀ᵐ ω ∂Q, ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
      pair (Z ω) t = m + (1 / 2 : ℝ) * (∫ s in (0 : ℝ)..t, lap (Z ω) s) + M ω t := by
  have he (q : ℚ) : ∀ᵐ ω ∂Q, 0 < (q : ℝ) →
      (∫ t in (0 : ℝ)..q, driftResidual pair lap (Z ω) t) =
        ∫ t in (0 : ℝ)..q, m + M ω t := by
    by_cases hq : 0 < (q : ℝ)
    · let F (p : E × ℝ) := (∫ t in (0 : ℝ)..q, driftResidual pair lap p.1 t) - p.2
      have hF : Continuous F := ((hc q hq).comp continuous_fst).sub continuous_snd
      have heq (n : ℕ) : ∀ᵐ ω ∂P n, F (X n ω, Jn n q ω) = q * mn n := by
        filter_upwards [hpre n, integral_time_ibp (hn n) (mn n) q hq] with ω hω hJ
        apply sub_eq_iff_eq_add.mpr
        rw [← hJ]
        apply intervalIntegral.integral_congr_ae
        rw [uIoc_of_le hq.le]
        filter_upwards [(ae_restrict_iff' measurableSet_Ioi).mp hω] with t ht htq
        unfold driftResidual
        rw [ht htq.1]
        abel
      have hlim := ae_const_of_law ((hl q hq).continuous_comp hF) heq
        (hm.const_mul (q : ℝ))
      filter_upwards [hlim, integral_time_ibp hb m q hq] with ω hω hJ _
      rw [hJ]
      exact sub_eq_iff_eq_add.mp hω
    · exact ae_of_all _ fun _ h => (hq h).elim
  filter_upwards [hi, hb.1, ae_all_iff.mpr he] with ω hω hM he'
  have heq := rational_primitive_eq hω
    (fun N => (intervalIntegrable_const (c := m)).add (hM N)) he'
  filter_upwards [heq] with t ht
  unfold driftResidual at ht
  rw [sub_eq_iff_eq_add.mp ht]
  abel

end
end G17Closed.Conditional
