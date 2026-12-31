import Unified.DotTakeover.G04Laplace.G04DualCompareBoundV2

open MeasureTheory Set Filter Unified
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace G04.Dual.CompareBound

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {σ : Ω → WithTop ℝ≥0}
  {T : ℝ≥0}
variable {f : ℝ →ᵇ ℝ} {μ : FiniteMeasure ℝ} {v : Paths.Field Ω}
  {J : Ω → List Hit} {α γ ε L B : ℝ} {b : Branch}

/-- Lebesgue-integrable forward density tests are integrable against the
actual surviving dual endpoint on almost every dual outcome. -/
theorem integrable_alive_ae
    (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    {g : ℝ → ℝ} (hg : Measurable g) (hn : ∀ x, 0 ≤ g x)
    (hi : Integrable g) :
    ∀ᵐ ω ∂P.restrict (aliveSet σ T), Integrable g (X T ω).toMeasure := by
  have hq : (∫⁻ x, ENNReal.ofReal (g x)) < ∞ :=
    (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mp hi.hasFiniteIntegral
  have htop : (∫⁻ ω, ∫⁻ x, ENNReal.ofReal (g x) ∂(X T ω).toMeasure
        ∂P.restrict (aliveSet σ T)) < ∞ :=
    lt_of_le_of_lt (alive_lintegral_bound h _ hg.ennreal_ofReal)
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hq)
  have hm : Measurable (fun ω => ∫⁻ x, ENNReal.ofReal (g x) ∂(X T ω).toMeasure) :=
    (Measure.measurable_lintegral hg.ennreal_ofReal).comp
      (terminal_measurable h.stopped.adapted (T:=T))
  filter_upwards [ae_lt_top' hm.aemeasurable htop.ne] with ω hω
  exact ⟨hg.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (ae_of_all _ hn)).mpr hω⟩

/-- On the same stopped dual outcome, the Laplace error is bounded by
the integral of the absolute difference of the original two density tests. -/
theorem alive_laplace_diff_ae
    (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    {u p : ℝ → ℝ} (hu : Measurable u) (hp : Measurable p)
    (hun : ∀ x, 0 ≤ u x) (hpn : ∀ x, 0 ≤ p x)
    (hui : Integrable u) (hpi : Integrable p) :
    ∀ᵐ ω ∂P.restrict (aliveSet σ T),
      ENNReal.ofReal |Real.exp (-(∫ y, u y ∂(X T ω).toMeasure)) -
          Real.exp (-(∫ y, p y ∂(X T ω).toMeasure))| ≤
        ∫⁻ y, ENNReal.ofReal |u y-p y| ∂(X T ω).toMeasure := by
  filter_upwards [integrable_alive_ae h hu hun hui, integrable_alive_ae h hp hpn hpi] with ω hi hj
  refine (ENNReal.ofReal_le_ofReal
    (exp_neg_lipschitz_nonneg (integral_nonneg hun) (integral_nonneg hpn))).trans ?_
  rw [← integral_sub hi hj]
  have hD : Integrable (fun y => |u y-p y|) (X T ω).toMeasure := by
    simpa [Real.norm_eq_abs] using (hi.sub hj).norm
  rw [← ofReal_integral_eq_lintegral_ofReal hD (ae_of_all _ fun y => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (by
    simpa [Real.norm_eq_abs] using
      (norm_integral_le_integral_norm (f:=fun y => u y-p y) (μ:=(X T ω).toMeasure)))

/-- This is the exact TV coefficient in the original comparison, on the
independent product law. The forward outcomes stay on their original
space. The density test may depend on the forward outcome. -/
theorem product_alive_laplace_diff {S : Type*} [MeasurableSpace S] {Q : Measure S}
    (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    (u p : S → ℝ → ℝ) (hu : Measurable (Function.uncurry u))
    (hp : Measurable (Function.uncurry p))
    (hun : ∀ ξ y, 0 ≤ u ξ y) (hpn : ∀ ξ y, 0 ≤ p ξ y)
    (hi : ∀ᵐ ξ ∂Q, Integrable (u ξ) ∧ Integrable (p ξ)) :
    (∫⁻ ξ, ∫⁻ ω,
      ENNReal.ofReal |Real.exp (-(∫ y, u ξ y ∂(X T ω).toMeasure)) -
        Real.exp (-(∫ y, p ξ y ∂(X T ω).toMeasure))|
       ∂P.restrict (aliveSet σ T) ∂Q)
    ≤ ENNReal.ofReal ‖f‖ * (∫⁻ ξ, ∫⁻ y, ENNReal.ofReal |u ξ y-p ξ y| ∂volume ∂Q) := by
  refine le_trans (lintegral_mono_ae ?_)
    (product_alive_lintegral_bound h (fun ξ y => ENNReal.ofReal |u ξ y-p ξ y|)
      (by
        change Measurable (fun z : S × ℝ => ENNReal.ofReal |u z.1 z.2-p z.1 z.2|)
        simpa [Real.norm_eq_abs, Function.uncurry] using (hu.sub hp).norm.ennreal_ofReal))
  filter_upwards [hi] with ξ hξ
  exact lintegral_mono_ae
    (alive_laplace_diff_ae h (hu.comp measurable_prodMk_left) (hp.comp measurable_prodMk_left)
      (hun ξ) (hpn ξ) hξ.1 hξ.2)

/-- The original cutoff symbol gap, with a bounded nonnegative
Laplace weight. The α exponent belongs to occupation, not the symbol. -/
theorem weighted_gap_le (b : Branch) {ε q x w : ℝ} (he : 0 < ε)
    (hq : b.index < q) (hq2 : q ≤ 2) (hx : 0 ≤ x)
    (_hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    ENNReal.ofReal (w * (x ^ b.index - b.symbol ε x)) ≤
      ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index)) * ENNReal.ofReal (x ^ q) := by
  obtain ⟨hn, hbound⟩ := b.gap he hq hq2 hx
  have hc : 0 ≤ b.gapConst q * ε ^ (q-b.index) :=
    mul_nonneg (gapConst_nonneg b hq) (Real.rpow_nonneg he.le _)
  rw [← ENNReal.ofReal_mul hc]
  exact ENNReal.ofReal_le_ofReal (calc
    _ ≤ 1 * (x ^ b.index-b.symbol ε x) := mul_le_mul_of_nonneg_right hw1 hn
    _ ≤ _ := by simpa using hbound)

/-- All error payments are integrated against the actual physical stopped
occupation from R24 and the original forward law Q. The only conditional
input here, not claimed proved by this lemma, is the forward q-moment bound
uniform on the interior time window. The result is exactly proportional to B. -/
theorem stopped_gap_integral [IsProbabilityMeasure P] {S : Type*} [MeasurableSpace S]
    {Q : Measure S} (h : Lock.Frozen P F f μ X v σ J α γ b ε L B T)
    {q : ℝ} (hq : b.index < q) (hqα : q < α)
    (u : S → ℝ × ℝ → ℝ) (w : Ω → S → ℝ × ℝ → ℝ)
    (hun : ∀ ξ p, 0 ≤ u ξ p) (hw : ∀ ω ξ p, w ω ξ p ∈ Icc (0:ℝ) 1)
    (M : ℝ≥0∞)
    (hm : ∀ p : ℝ × ℝ, p.1 ∈ Ioc (0:ℝ) (T:ℝ) →
        (∫⁻ ξ, ENNReal.ofReal ((u ξ p)^q) ∂Q) ≤ M) :
    (∫⁻ ω, ∫⁻ p, ∫⁻ ξ,
      ENNReal.ofReal (w ω ξ p * ((u ξ p)^b.index - b.symbol ε (u ξ p))) ∂Q
        ∂occ α v σ T ω ∂P) ≤
      ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index)) * M * ENNReal.ofReal B := by
  let K := ENNReal.ofReal (b.gapConst q * ε ^ (q-b.index))
  have hk : K ≠ ∞ := ENNReal.ofReal_ne_top
  have hq2 := hqα.le.trans h.stopped.alpha.2
  have hp (ω : Ω) :
      (∫⁻ p, ∫⁻ ξ, ENNReal.ofReal (w ω ξ p *
          ((u ξ p)^b.index - b.symbol ε (u ξ p))) ∂Q ∂occ α v σ T ω) ≤
      K * M * occ α v σ T ω univ := by
    calc
      _ ≤ ∫⁻ p, K*M ∂occ α v σ T ω := by
        apply lintegral_mono_ae
        filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ω] with p hp
        have ht : endTime T σ ω ≤ T := min_le_left _ _
        have hpT : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hp.1, hp.2.trans (by exact_mod_cast ht)⟩
        refine (lintegral_mono (fun ξ => weighted_gap_le b h.stopped.eps.1 hq hq2
          (hun ξ p) (hw ω ξ p).1 (hw ω ξ p).2)).trans ?_
        rw [lintegral_const_mul' _ _ hk]
        exact mul_le_mul_of_nonneg_left (hm p hpT) bot_le
      _ = _ := by simp
  refine (lintegral_mono_ae (g:=fun _ => K * M * ENNReal.ofReal B) ?_).trans_eq ?_
  · filter_upwards [h.stopped.cap] with ω hc
    exact (hp ω).trans (mul_le_mul_of_nonneg_left hc bot_le)
  · simp [K]

#print axioms integrable_alive_ae
#print axioms alive_laplace_diff_ae
#print axioms product_alive_laplace_diff
#print axioms weighted_gap_le
#print axioms stopped_gap_integral

end G04.Dual.CompareBound
