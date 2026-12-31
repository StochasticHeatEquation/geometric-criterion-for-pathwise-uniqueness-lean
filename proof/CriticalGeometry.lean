module
public import SHEClosed
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.VectorMeasure.Decomposition.Jordan
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public section

open Filter Set MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal
namespace CriticalGeometry

theorem criticalRate {h e : ℕ → ℝ} {k ρ : ℝ}
    (hp : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0))
    (he : ∀ᶠ n in atTop, 0 ≤ e n)
    (small : Tendsto (fun n => e n / h n ^ ρ) atTop (𝓝 0))
    (threshold : 1 ≤ k + ρ) :
    Tendsto (fun n => h n ^ k * e n / h n) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small ?_ ?_
  · filter_upwards [he] with n hn
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (hp n).le _) hn) (hp n).le
  filter_upwards [he, ht.eventually (gt_mem_nhds zero_lt_one)] with n hn hu
  have bound := Real.rpow_le_rpow_of_exponent_ge (hp n) hu.le threshold
  rw [Real.rpow_one, Real.rpow_add (hp n)] at bound
  apply (div_le_div_iff₀ (hp n) (Real.rpow_pos_of_pos (hp n) ρ)).mpr
  convert mul_le_mul_of_nonneg_left bound hn using 1
  ring

theorem threshold {α γ ρ : ℝ} (ha : 1 < α) (_ha' : α ≤ 2)
    (_hg : 1 / α ≤ γ) (hg' : γ < 1) :
    1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1 ↔
    1 ≤ (3 - α) / (2 * (α - α * γ)) + ρ := by
  have hd : 0 < α * (1 - γ) := mul_pos (by linarith) (by linarith)
  rw [← mul_one_sub, mul_comm 2 (α * _), div_mul_eq_div_div _ (α * (1 - γ)) 2]
  constructor <;> intro h <;> linarith

theorem exponentOrder {f : ℝ → ℝ} {c C a b : ℝ} (hc : 0 < c)
    (bounds : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ^ a ≤ f h ∧ f h ≤ C * h ^ b) :
    a ≥ b := by
  by_contra! h
  have ht : Tendsto (fun t : ℝ => C * t ^ (b-a)) (𝓝[>] 0) (𝓝 0) := by
    have hba := sub_pos.mpr h
    simpa [Real.zero_rpow hba.ne'] using
      (Real.continuousAt_rpow_const 0 (b-a) (.inr hba.le)).continuousWithinAt
        (s := Ioi 0) |>.tendsto.const_mul C
  apply hc.not_ge
  apply ge_of_tendsto ht
  filter_upwards [bounds, self_mem_nhdsWithin] with t hft (ht' : 0 < t)
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos ht' a)
  rw [mul_assoc, ← Real.rpow_add ht', sub_add_cancel]
  exact hft.1.trans hft.2

theorem returnUnique {f : ℝ → ℝ} {c C d D a b : ℝ} (hc : 0 < c) (hd : 0 < d)
    (ha : ∀ᶠ h in 𝓝[>] (0 : ℝ), c * h ^ a ≤ f h ∧ f h ≤ C * h ^ a)
    (hb : ∀ᶠ h in 𝓝[>] (0 : ℝ), d * h ^ b ≤ f h ∧ f h ≤ D * h ^ b) :
    a = b := by
  apply le_antisymm
  · exact exponentOrder hd ((ha.and hb).mono fun _ u => ⟨u.2.1, u.1.2⟩)
  exact exponentOrder hc ((ha.and hb).mono fun _ u => ⟨u.1.1, u.2.2⟩)

theorem boundaryDimension {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (A : Ω → Set ℝ) (B : Ω → Measure ℝ)
    (closed : ∀ ω, IsClosed (A ω))
    (meas : ∀ u v : ℝ, MeasurableSet {ω | (A ω ∩ Ioo u v).Nonempty})
    {ρ C T : ℝ} (hρ : 0 < ρ) (hu : ρ < 1/2) (ht : 0 < T)
    (hit : ∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
      P.real {ω | (A ω ∩ Ioo (x-r) (x+r)).Nonempty} ≤ C * r ^ (2 * ρ))
    (support : ∀ᵐ ω ∂P, IsLocallyFiniteMeasure (B ω) ∧ (B ω).support = A ω)
    (energy : ∀ s : ℝ, 0 < s → s < 1 - 2 * ρ → ∀ a b : ℝ, ∀ᵐ ω ∂P,
      (∫⁻ x in Icc a b, ∫⁻ y in Icc a b, (edist x y ^ s)⁻¹ ∂B ω ∂B ω) < ∞) :
    ∀ᵐ ω ∂P, ∀ I : Set ℝ, IsOpen I → (A ω ∩ I).Nonempty →
      dimH (A ω ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  obtain ⟨s, _, hs, lim⟩ := exists_seq_strictMono_tendsto' (show 0 < 1 - 2 * ρ by linarith)
  filter_upwards [SHEClosed.dimension_upper P A closed meas hρ hu (Real.sqrt_pos.mpr ht) hit,
    support, ae_all_iff.mpr fun n => ae_all_iff.mpr fun m : ℕ =>
      energy (s n) (hs n).1 (hs n).2 (-m) m] with ω upper mass finite
  intro I ho meet
  refine le_antisymm ((dimH_mono inter_subset_left).trans upper) ?_
  have := mass.1
  rw [← mass.2] at meet ⊢
  apply le_of_tendsto (ENNReal.tendsto_ofReal lim)
  filter_upwards with n
  refine SHEClosed.dimension_lower (B ω) (hs n).1 ?_ ho meet
  intro a b
  obtain ⟨m, hm⟩ := exists_nat_gt (max (-a) b)
  have sub : Icc a b ⊆ Icc (-(m : ℝ)) m :=
    Icc_subset_Icc (by linarith [le_max_left (-a) b]) (by linarith [le_max_right (-a) b])
  refine lt_of_le_of_lt ?_ (finite n m)
  exact lintegral_mono' (restrict_mono sub le_rfl) fun _ =>
    lintegral_mono' (restrict_mono sub le_rfl) (fun _ => le_rfl)

theorem defectDecay {d B : ℕ → ℝ} {K : ℝ}
    (mono : Antitone B) (pos : ∀ n, 0 ≤ B n)
    (bound : ∀ᶠ n in atTop, 0 ≤ d n ∧ d n ≤ K * (B n - B (n+1))) :
    Tendsto d atTop (𝓝 0) := by
  have lim := tendsto_atTop_ciInf mono (show BddBelow (range B) from
    ⟨0, by rintro _ ⟨i,rfl⟩; exact pos i⟩)
  have diff := (lim.sub (lim.comp (tendsto_add_atTop_nat 1))).const_mul K
  rw [sub_self, mul_zero] at diff
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds diff
    (bound.mono fun _ h => h.1) (bound.mono fun _ h => h.2)

theorem integratedError {d e : ℕ → ℝ} {C : ℝ} (hc : 0 < C)
    (decay : Tendsto d atTop (𝓝 0))
    (estimate : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
      0 ≤ e n ∧ e n ≤ ε * C + K * d n) :
    Tendsto e atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro δ hd
  obtain ⟨K, hk⟩ := estimate (δ / 2 / C) (div_pos (half_pos hd) hc)
  have lim := decay.const_mul K
  rw [mul_zero] at lim
  filter_upwards [hk, lim.eventually (gt_mem_nhds (half_pos hd))] with n hn hδ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hn.1]
  rw [div_mul_cancel₀ _ hc.ne'] at hn
  linarith

open scoped ContDiff in
theorem criticalDistribution {G : ℝ → ℝ} (hG : LocallyIntegrableOn G (Ioi 0))
    {h : ℕ → ℝ} {k ρ : ℝ} (hp : ∀ n, 0 < h n) (ht : Tendsto h atTop (𝓝 0))
    (thresholdRate : 1 ≤ k + ρ)
    (localBound : ∀ a b : ℝ, 0 < a → a ≤ b → ∃ E : ℕ → ℝ → ℝ,
      Tendsto (fun n ↦ (∫ s in Icc a b, E n s) / h n ^ ρ) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, IntegrableOn (E n) (Icc a b) ∧
        ∀ᵐ s ∂volume.restrict (Icc a b), 0 ≤ E n s ∧
          (∫ r in Icc (0 : ℝ) 1,
            G (s + h n * r) - Real.exp (h n * r / 2) * G s) ≤ h n ^ k * E n s)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (hs : tsupport φ ⊆ Ioi 0) (hpos : ∀ s, 0 ≤ φ s) :
    -(∫ s in Ioi (0 : ℝ), G s * deriv φ s) ≤ (∫ s in Ioi (0 : ℝ), G s * φ s) / 2 := by
  refine SHEClosed.averaged_distribution hG hp ht ?_ φ hφ hc hs hpos
  intro a b ha hab
  obtain ⟨E, he, hE⟩ := localBound a b ha hab
  refine ⟨fun n s => h n ^ k * E n s, ?_, ?_⟩
  · simp only [integral_const_mul]
    exact criticalRate hp ht (hE.mono fun _ hn =>
      integral_nonneg_of_ae (hn.2.mono fun _ h' => h'.1)) he thresholdRate
  filter_upwards [hE] with n hn
  exact ⟨hn.1.const_mul _, hn.2.mono fun _ u =>
    ⟨mul_nonneg (Real.rpow_nonneg (hp n).le _) u.1, u.2⟩⟩

open Real (smoothTransition)
open scoped ContDiff in
theorem distributionZeroOn {G : ℝ → ℝ} (hG : LocallyIntegrableOn G (Ioi 0))
    (pos : ∀ s, 0 ≤ G s) (initial : Tendsto G (𝓝[>] 0) (𝓝 0))
    (dist : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      tsupport φ ⊆ Ioi 0 → (∀ s, 0 ≤ φ s) →
      -(∫ s in Ioi (0 : ℝ), G s * deriv φ s) ≤ (∫ s in Ioi (0 : ℝ), G s * φ s) / 2)
    {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    ∀ᵐ s ∂volume.restrict (Icc a b), G s = 0 := by
  let W := fun t : ℝ => Real.exp (-t)
  have hw : ContDiff ℝ ∞ W := contDiff_id.neg.exp
  have iw := (hG.integrableOn_compact_subset ((Icc_subset_Ioi_iff hab).mpr ha)
    isCompact_Icc).mul_continuousOn hw.continuous.continuousOn isCompact_Icc
  have pw (t : ℝ) : 0 ≤ G t * W t := mul_nonneg (pos _) (Real.exp_pos _).le
  suffices hz : (∫ s in Icc a b, G s * W s) ≤ 0 by
    have z := (integral_eq_zero_iff_of_nonneg pw iw).mp
      (le_antisymm hz (integral_nonneg pw))
    filter_upwards [z] with t ht
    exact (mul_eq_zero.mp ht).resolve_right (Real.exp_pos _).ne'
  apply le_of_forall_pos_le_add
  intro ε he
  obtain ⟨u, hu, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (initial.eventually (gt_mem_nhds (half_pos he)))
  obtain ⟨d, hd, hd'⟩ := exists_between (lt_min ha (show 0 < u from hu))
  let l := d/2
  have hl : 0 < l := half_pos hd
  have da := (lt_min_iff.mp hd').1
  have du := (lt_min_iff.mp hd').2
  have lb : l ≤ b + 1 := by dsimp [l]; linarith
  let L := fun t : ℝ => smoothTransition ((t-l)/l)
  let R := fun t : ℝ => smoothTransition (b+1-t)
  let φ := fun t => L t * R t * W t
  have hL : ContDiff ℝ ∞ L := Real.smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const l)
  have hR : ContDiff ℝ ∞ R := Real.smoothTransition.contDiff.comp
    (contDiff_const.sub contDiff_id)
  have hφ : ContDiff ℝ ∞ φ := (hL.mul hR).mul hw
  have h1 {t} (ht : d ≤ t) : L t = 1 :=
    Real.smoothTransition.one_of_one_le ((le_div_iff₀ hl).mpr (by dsimp [l]; linarith))
  have h0 {t} (ht : t ≤ l) : L t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr ht) hl.le)
  have supp : Function.support φ ⊆ Icc l (b+1) := by
    intro t ht
    constructor
    · exact le_of_not_ge fun h => ht (by simp [φ, h0 h])
    exact le_of_not_ge fun h => ht (by
      simp [φ, R, Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr h)])
  have sp : tsupport φ ⊆ Icc l (b+1) := closure_minimal supp isClosed_Icc
  have incl := (Icc_subset_Ioi_iff lb).mpr hl
  have pp (t) : 0 ≤ φ t := mul_nonneg (mul_nonneg
    (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)) (Real.exp_pos _).le
  have test := dist φ hφ (.of_support_subset_isCompact isCompact_Icc supp) (sp.trans incl) pp
  have restrict (f : ℝ → ℝ) (hf : tsupport f ⊆ Icc l (b+1)) :
      (∫ t in Ioi (0 : ℝ), G t * f t) = ∫ t in Icc l (b+1), G t * f t := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
      mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun hx => ht (incl (hf hx)))),
      setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht =>
        mul_eq_zero_of_right _ (image_eq_zero_of_notMem_tsupport (fun hx => ht (hf hx)))]
  rw [restrict _ (tsupport_deriv_subset.trans sp), restrict _ sp] at test
  have ig := hG.integrableOn_compact_subset incl isCompact_Icc
  have ip := ig.mul_continuousOn hφ.continuous.continuousOn isCompact_Icc
  have idp := ig.mul_continuousOn (hφ.continuous_deriv (by simp)).continuousOn isCompact_Icc
  have cd := hL.continuous_deriv (by simp)
  have major : (∫ t in Icc l (b+1), G t * deriv φ t + G t * φ t) ≤
      ∫ t in Icc l (b+1), ε/2 * deriv L t := by
    refine setIntegral_mono_on (idp.add ip) (cd.integrableOn_Icc.const_mul _)
      measurableSet_Icc ?_
    intro t ht
    have dl : 0 ≤ deriv L t := Monotone.deriv_nonneg (show Monotone L from
      fun _ _ h => Real.smoothTransition.monotone
        (div_le_div_of_nonneg_right (sub_le_sub_right h _) hl.le))
    have dr : deriv R t ≤ 0 := Antitone.deriv_nonpos (show Antitone R from
      fun _ _ h => Real.smoothTransition.monotone (sub_le_sub_left h _))
    have dw : HasDerivAt W (-W t) t := by
      simpa [W] using (hasDerivAt_id' t).neg.exp
    have dp := (((hL.differentiable (by simp) t).hasDerivAt.mul
      (hR.differentiable (by simp) t).hasDerivAt).mul dw).deriv
    have gl : G t * deriv L t ≤ ε/2 * deriv L t := by
      by_cases h : t ≤ d
      · exact mul_le_mul_of_nonneg_right
          (le_of_lt (hsmall (show t ∈ Ioo 0 u from ⟨incl ht,h.trans_lt du⟩))) dl
      have eq : L =ᶠ[𝓝 t] fun _ => 1 :=
        (lt_mem_nhds (not_le.mp h)).mono fun _ hx => h1 hx.le
      simp [eq.deriv_eq]
    have wt : 0 < W t := Real.exp_pos _
    have rw1 : R t * W t ≤ 1 := (mul_le_of_le_one_left wt.le (Real.smoothTransition.le_one _)).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_of_lt (incl ht))))
    have neg := mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (pos t) (show 0 ≤ L t from Real.smoothTransition.nonneg _)) wt.le) dr
    change G t * deriv (L * R * W) t + G t * (L t * R t * W t) ≤ _
    rw [dp, Pi.mul_apply]
    linarith [mul_le_of_le_one_right (mul_nonneg (pos t) dl) rw1]
  rw [integral_add idp ip, integral_const_mul, integral_Icc_eq_integral_Ioc (x := l)
    (y := b+1) (f := deriv L), ← intervalIntegral.integral_of_le lb,
    intervalIntegral.integral_deriv_eq_sub (fun x _ => hL.differentiable (by simp) x)
      (cd.intervalIntegrable _ _), h1 (by linarith : d ≤ b+1), h0 le_rfl] at major
  have sub : Icc a b ⊆ Icc l (b+1) := Icc_subset_Icc (by dsimp [l]; linarith) (by linarith)
  have eq : (∫ s in Icc a b, G s * W s) = ∫ s in Icc a b, G s * φ s := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro t ht
    simp [φ, h1 (da.le.trans ht.1), R,
      Real.smoothTransition.one_of_one_le (show 1 ≤ b+1-t by linarith [ht.2])]
  rw [eq]
  refine (setIntegral_mono_set ip (ae_of_all _ fun t => mul_nonneg (pos t) (pp t))
    (ae_of_all _ fun _ => @sub _)).trans ?_
  linarith

theorem positiveTimeCover {p : ℝ → Prop}
    (loc : ∀ a b : ℝ, 0 < a → a ≤ b → ∀ᵐ t ∂volume.restrict (Icc a b), p t) :
    ∀ᵐ t ∂volume.restrict (Ioi 0), p t := by
  have cover : Ioi (0 : ℝ) ⊆ ⋃ n : ℕ, Icc ((n : ℝ)+1)⁻¹ ((n : ℝ)+1) := by
    intro t ht
    have tp : 0 < t := ht
    obtain ⟨n, hn⟩ := exists_nat_gt (max t⁻¹ t)
    exact mem_iUnion.mpr ⟨n, (inv_le_comm₀ (by positivity) tp).mpr
      (by linarith [le_max_left t⁻¹ t]), by linarith [le_max_right t⁻¹ t]⟩
  apply ae_restrict_of_ae_restrict_of_subset cover
  apply (ae_restrict_iUnion_iff _ _).mpr
  intro n
  have h : (1 : ℝ) ≤ n + 1 := by simp
  exact loc _ _ (by positivity) ((inv_le_one_of_one_le₀ h).trans h)

theorem rightPath {X : Type*} [TopologicalSpace X] [T2Space X] {f g : ℝ → X}
    (right : ∀ t, 0 ≤ t → ContinuousWithinAt f (Ioi t) t ∧ ContinuousWithinAt g (Ioi t) t)
    (eq : ∀ᵐ t ∂volume.restrict (Ioi 0), f t = g t) :
    ∀ t, 0 ≤ t → f t = g t := by
  intro t ht
  refine tendsto_nhds_unique_of_frequently_eq (right t ht).1 (right t ht).2 ?_
  intro h
  obtain ⟨b, hb, sub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp h
  have eq' := ae_restrict_of_ae_restrict_of_subset
    (show Ioo t b ⊆ Ioi 0 from fun _ hu => ht.trans_lt hu.1) eq
  obtain ⟨u, hu, eu⟩ := exists_mem_of_measure_ne_zero_of_ae
    (isOpen_Ioo.measure_pos volume (nonempty_Ioo.mpr hb)).ne' eq'
  exact sub hu eu

theorem pathCollapse {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [T2Space X]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ → X} {D : ℝ → Ω → ℝ}
    (right : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ContinuousWithinAt (f ω) (Ioi t) t ∧
      ContinuousWithinAt (g ω) (Ioi t) t)
    (meas : MeasurableSet {z : ℝ × Ω | f z.2 z.1 = g z.2 z.1})
    (metric : ∀ᵐ t ∂volume.restrict (Ioi 0), Integrable (D t) P ∧
      ∀ᵐ ω ∂P, 0 ≤ D t ω ∧ (D t ω = 0 → f ω t = g ω t))
    (zero : ∀ᵐ t ∂volume.restrict (Ioi 0), (∫ ω, D t ω ∂P) = 0) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → f ω t = g ω t := by
  have eq : ∀ᵐ t ∂volume.restrict (Ioi 0), ∀ᵐ ω ∂P, f ω t = g ω t := by
    filter_upwards [metric,zero] with t h z
    have d := (integral_eq_zero_iff_of_nonneg_ae (h.2.mono fun _ u => u.1) h.1).mp z
    filter_upwards [h.2,d] with ω u v
    exact u.2 v
  filter_upwards [right, (ae_ae_comm (p := fun t ω => f ω t = g ω t) meas).mp eq] with ω r e
  exact rightPath r e

noncomputable def weight (x : ℝ) := Real.exp (-Real.sqrt (1 + x^2))

noncomputable def gap (μ ν : FiniteMeasure ℝ) : ℝ :=
  ∫ x, weight x ∂((μ : Measure ℝ).toSignedMeasure -
    (ν : Measure ℝ).toSignedMeasure).totalVariation

theorem gap_nonneg (μ ν : FiniteMeasure ℝ) : 0 ≤ gap μ ν :=
  integral_nonneg fun _ => (Real.exp_pos _).le

theorem gap_separates {μ ν : FiniteMeasure ℝ} (hz : gap μ ν = 0) : μ = ν := by
  let σ := (μ : Measure ℝ).toSignedMeasure - (ν : Measure ℝ).toSignedMeasure
  have pos (x : ℝ) : 0 < weight x := Real.exp_pos _
  have iw : Integrable weight σ.totalVariation := by
    apply (integrable_const (1 : ℝ)).mono'
    · have hc : Continuous weight := by unfold weight; fun_prop
      exact hc.aestronglyMeasurable
    exact ae_of_all _ fun x => by
      rw [Real.norm_of_nonneg (pos x).le]
      exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.sqrt_nonneg _))
  have hn : σ.totalVariation univ = 0 := by
    by_contra hn
    apply (ne_of_gt ((integral_pos_iff_support_of_nonneg (fun x => (pos x).le) iw).mpr ?_)) hz
    have supp : Function.support weight = univ := eq_univ_of_forall fun x => (pos x).ne'
    rw [supp]
    exact pos_of_ne_zero hn
  apply FiniteMeasure.toMeasure_injective
  apply Measure.ext
  intro S hS
  have eq := σ.null_of_totalVariation_zero (measure_mono_null (subset_univ S) hn)
  unfold σ at eq
  rw [_root_.sub_apply, toSignedMeasure_apply_measurable hS,
    toSignedMeasure_apply_measurable hS, sub_eq_zero] at eq
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp eq

noncomputable def scale (n : ℕ) : ℝ := ((402 : ℝ)⁻¹)^n

noncomputable def spatialError {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (E : ℕ → ℝ → ℝ → Ω → ℝ) (n : ℕ) (s : ℝ) : ℝ :=
  ∫ x, weight x * ∫ w, max (E n s x w) 0 ∂P

noncomputable def meanGap {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f g : Ω → ℝ → FiniteMeasure ℝ) (s : ℝ) :=
  ∫ w, gap (f w s) (g w s) ∂P

theorem criticalPair {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ → FiniteMeasure ℝ}
    {α γ ρ : ℝ} (ha : 1 < α) (ha' : α ≤ 2) (hg : 1 / α ≤ γ) (hg' : γ < 1)
    (_hr : 0 < ρ) (_hr' : ρ < 1/2)
    (dim : 1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1)
    (right : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ContinuousWithinAt (f ω) (Ioi t) t ∧
      ContinuousWithinAt (g ω) (Ioi t) t)
    (meas : MeasurableSet {z : ℝ × Ω | f z.2 z.1 = g z.2 z.1})
    (ig : ∀ᵐ t ∂volume.restrict (Ioi 0), Integrable (fun w => gap (f w t) (g w t)) P)
    (loc : LocallyIntegrableOn (meanGap P f g) (Ioi 0))
    (initial : Tendsto (meanGap P f g) (𝓝[>] 0) (𝓝 0))
    (E : ℕ → ℝ → ℝ → Ω → ℝ)
    (comparison : ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400 * scale n)),
      (∫ r in Icc (0 : ℝ) 1, meanGap P f g (s + scale n * r) -
        Real.exp (scale n * r / 2) * meanGap P f g s) ≤
        scale n ^ ((3 - α) / (2 * (α - α * γ))) * spatialError P E n s)
    (small : ∀ a b : ℝ, 0 < a → a < b →
      (∀ᶠ n in atTop, IntegrableOn (spatialError P E n) (Icc a b)) ∧
      Tendsto (fun n => (∫ s in Icc a b, spatialError P E n s) / scale n ^ ρ)
        atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → f ω t = g ω t := by
  refine pathCollapse (D := fun t w => gap (f w t) (g w t)) right meas
    (ig.mono fun _ hi => ⟨hi, ae_of_all _ fun _ => ⟨gap_nonneg _ _, gap_separates⟩⟩) ?_
  have pos (s) : 0 ≤ meanGap P f g s := integral_nonneg fun _ => gap_nonneg _ _
  have hp : ∀ n, 0 < scale n := by intro n; unfold scale; positivity
  have ht : Tendsto scale atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  refine positiveTimeCover fun a b a0 ab =>
    distributionZeroOn loc pos initial
      (criticalDistribution loc hp ht ((threshold ha ha' hg hg').mp dim) ?_) a0 ab
  intro a b ha hab
  have h := small a (b+1) ha (by linarith)
  have event := ht.const_mul (400 : ℝ)
  rw [mul_zero] at event
  refine ⟨spatialError P E, ?_, ?_⟩
  · rcases hab.eq_or_lt with rfl|lt
    · simp
    exact (small a b ha lt).2
  filter_upwards [h.1, event.eventually (gt_mem_nhds ha)] with n hn hn'
  refine ⟨hn.mono_set (Icc_subset_Icc le_rfl (by linarith)), ?_⟩
  exact (ae_restrict_of_ae_restrict_of_subset ((Icc_subset_Ioi_iff hab).mpr hn')
    (comparison n)).mono fun _ u =>
      ⟨integral_nonneg fun _ => mul_nonneg (Real.exp_pos _).le
        (integral_nonneg fun _ => le_max_right _ _), u⟩


/-- Pointwise local control integrated against a finite weighted measure.
Use this after taking expectations if the bound only holds in expectation. -/
theorem localToGlobal {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsFiniteMeasure μ]
    {E D : ℕ → S → ℝ} {B : ℕ → ℝ} {ρ C A : ℝ}
    (hc : 0 < C) (mono : Antitone B) (pos : ∀ n, 0 ≤ B n)
    (tel : ∀ᶠ n in atTop, 0 ≤ (∫ x, D n x ∂μ) / scale n ^ ρ ∧
      (∫ x, D n x ∂μ) / scale n ^ ρ ≤ A * (B n - B (n+1)))
    (localEst : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
      Integrable (D n) μ ∧ AEStronglyMeasurable (E n) μ ∧
      ∀ᵐ x ∂μ, 0 ≤ E n x ∧ E n x ≤ ε * C * scale n ^ ρ + K * D n x) :
    (∀ᶠ n in atTop, Integrable (E n) μ) ∧
    Tendsto (fun n => (∫ x, E n x ∂μ) / scale n ^ ρ) atTop (𝓝 0) := by
  have estimate (ε : ℝ) (he : 0 < ε) : ∃ K : ℝ, ∀ᶠ n in atTop,
      Integrable (E n) μ ∧ 0 ≤ (∫ x, E n x ∂μ) / scale n ^ ρ ∧
      (∫ x, E n x ∂μ) / scale n ^ ρ ≤
        ε * (C * (μ.real univ + 1)) + K * ((∫ x, D n x ∂μ) / scale n ^ ρ) := by
    obtain ⟨K, hk⟩ := localEst ε he
    refine ⟨K, ?_⟩
    filter_upwards [hk] with n hn
    have hp : 0 < scale n ^ ρ := Real.rpow_pos_of_pos (by unfold scale; positivity) _
    have ci := integrable_const (μ := μ) (ε * C * scale n ^ ρ)
    have di := hn.1.const_mul K
    have ei := (ci.add di).mono' hn.2.1 (hn.2.2.mono fun x h => by
      rw [Real.norm_of_nonneg h.1]; exact h.2)
    refine ⟨ei, div_nonneg (integral_nonneg_of_ae (hn.2.2.mono fun _ h => h.1)) hp.le, ?_⟩
    have h := integral_mono_ae ei (ci.add di) (hn.2.2.mono fun _ u => u.2)
    simp only [Pi.add_apply] at h
    rw [integral_add ci di, integral_const, smul_eq_mul, integral_const_mul] at h
    apply (div_le_iff₀ hp).mpr
    rw [add_mul, mul_assoc K, div_mul_cancel₀ _ hp.ne']
    linarith [mul_pos (mul_pos he hc) hp]
  obtain ⟨_, hi⟩ := estimate 1 zero_lt_one
  exact ⟨hi.mono fun _ h => h.1, integratedError
    (mul_pos hc (add_pos_of_nonneg_of_pos measureReal_nonneg zero_lt_one))
    (defectDecay mono pos tel) fun ε he =>
      let ⟨K, hk⟩ := estimate ε he
      ⟨K, hk.mono fun _ hn => hn.2⟩⟩

/-- The deterministic final integration in weighted comparison. -/
theorem weightedComparison {G H J : ℝ → ℝ} {h k s : ℝ} (hh : 0 < h)
    (ig : IntegrableOn (fun r => G (s+h*r)) (Icc (0 : ℝ) 1))
    (ih : IntegrableOn H (Icc (0 : ℝ) 1))
    (ij : Integrable J)
    (heat : ∀ᵐ r ∂volume.restrict (Icc (0 : ℝ) 1), H r ≤ Real.exp (h*r/2) * G s)
    (identity : (∫ r in Icc (0 : ℝ) 1, G (s+h*r) - H r) = h ^ k * ∫ x, J x)
    {U : ℝ → ℝ} (iu : Integrable U) (upper : J ≤ᵐ[volume] U) :
    (∫ r in Icc (0 : ℝ) 1, G (s+h*r) - Real.exp (h*r/2) * G s) ≤ h ^ k * ∫ x, U x := by
  have ie : Continuous (fun r => Real.exp (h*r/2) * G s) := by fun_prop
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (integral_mono_ae ij iu upper)
    (Real.rpow_nonneg hh.le k))
  rw [← identity]
  exact integral_mono_ae (ig.sub ie.integrableOn_Icc) (ig.sub ih)
    (heat.mono fun _ hr => sub_le_sub_left hr _)

/-- Conversion of a bound at time scale r²/T to the dimension-upper hypothesis. -/
theorem hitScaling {T ρ C V M r p : ℝ} (ht : 0 < T) (hr : 0 < r)
    (hc : 0 ≤ C) (hv : V ≤ M) (hp : p ≤ C * (r ^ 2 / T) ^ ρ * V) :
    p ≤ (C * M / T ^ ρ) * r ^ (2 * ρ) := by
  refine hp.trans ((mul_le_mul_of_nonneg_left hv
    (mul_nonneg hc (Real.rpow_nonneg (div_nonneg (sq_nonneg r) ht.le) ρ))).trans_eq ?_)
  rw [Real.div_rpow (sq_nonneg _) ht.le, Real.rpow_mul hr.le, Real.rpow_two]
  ring


theorem weight_integrable : Integrable weight := by
  have hc : Continuous weight := by unfold weight; fun_prop
  have bound (x : ℝ) : ‖weight x‖ ≤ Real.exp (-|x|) := by
    rw [Real.norm_of_nonneg (show 0 ≤ weight x from (Real.exp_pos _).le)]
    exact Real.exp_le_exp.mpr (neg_le_neg (Real.abs_le_sqrt (by linarith)))
  have left : IntegrableOn weight (Iic 0) := by
    refine (integrableOn_exp_Iic 0).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simpa [abs_of_nonpos (show x ≤ 0 from hx)] using bound x
  have right : IntegrableOn weight (Ioi 0) := by
    refine (integrableOn_exp_neg_Ioi 0).mono' hc.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa [abs_of_pos (show 0 < x from hx)] using bound x
  simpa using left.union right

theorem spatialToTime {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {E : ℕ → ℝ → ℝ → Ω → ℝ} {D : ℕ → ℝ → ℝ → ℝ}
    {B : ℕ → ℝ} {a b C ρ A : ℝ} (hc : 0 < C)
    (mono : Antitone B) (pos : ∀ n, 0 ≤ B n)
    (tel : ∀ᶠ n in atTop, 0 ≤ (∫ s in Icc a b, ∫ x, weight x * D n s x) / scale n ^ ρ ∧
      (∫ s in Icc a b, ∫ x, weight x * D n s x) / scale n ^ ρ ≤ A * (B n - B (n+1)))
    (est : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
      IntegrableOn (fun s => ∫ x, weight x * D n s x) (Icc a b) ∧
      AEStronglyMeasurable (spatialError P E n) (volume.restrict (Icc a b)) ∧
      ∀ᵐ s ∂volume.restrict (Icc a b), Integrable (fun x => weight x * D n s x) ∧
        AEStronglyMeasurable (fun x => weight x * ∫ w, max (E n s x w) 0 ∂P) volume ∧
        ∀ᵐ x, (∫ w, max (E n s x w) 0 ∂P) ≤ ε * C * scale n ^ ρ + K * D n s x) :
    (∀ᶠ n in atTop, IntegrableOn (spatialError P E n) (Icc a b)) ∧
    Tendsto (fun n => (∫ s in Icc a b, spatialError P E n s) / scale n ^ ρ)
      atTop (𝓝 0) := by
  have wp (x : ℝ) : 0 ≤ weight x := (Real.exp_pos _).le
  have cpos : 0 < C * (∫ x, weight x) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hc.le (integral_nonneg wp)) zero_lt_one
  refine localToGlobal (D := fun n s => ∫ x, weight x * D n s x) cpos mono pos tel ?_
  intro ε he
  obtain ⟨K, hk⟩ := est ε he
  refine ⟨K, ?_⟩
  filter_upwards [hk] with n hn
  refine ⟨hn.1, hn.2.1, ?_⟩
  filter_upwards [hn.2.2] with s hs
  let U := fun x => weight x * ∫ w, max (E n s x w) 0 ∂P
  have up (x : ℝ) : 0 ≤ U x := mul_nonneg (wp _) (integral_nonneg fun _ => le_max_right _ _)
  refine ⟨integral_nonneg up, ?_⟩
  have ci := weight_integrable.const_mul (ε * C * scale n ^ ρ)
  have di := hs.1.const_mul K
  have le : U ≤ᵐ[volume] (fun x => ε * C * scale n ^ ρ * weight x) +
      (fun x => K * (weight x * D n s x)) := by
    filter_upwards [hs.2.2] with x hx
    simp only [Pi.add_apply, U]
    linarith [mul_le_mul_of_nonneg_left hx (wp x)]
  have iu := (ci.add di).mono' hs.2.1 (le.mono fun x h => by
    change ‖U x‖ ≤ _
    rw [Real.norm_of_nonneg (up x)]
    exact h)
  have h := integral_mono_ae iu (ci.add di) le
  simp only [Pi.add_apply] at h
  rw [integral_add ci di, integral_const_mul, integral_const_mul] at h
  change (∫ x, U x) ≤ _
  have hp : 0 < scale n ^ ρ := Real.rpow_pos_of_pos (by unfold scale; positivity) _
  linarith [mul_pos he hp]


/-- B n is the spatial integral of the coarser zoom at terminal time l.
The two-step shift is in time, while the zoom index changes by one. -/
theorem defectTransport {a b ρ : ℝ} (hab : a ≤ b)
    {D B : ℕ → ℝ → ℝ}
    (ib : ∀ n, IntegrableOn (B n) (Icc a (b+2)))
    (pos : ∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), 0 ≤ B n l)
    (mono : ∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), B (n+1) l ≤ B n l)
    (identity : ∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Icc a b),
      D n s / scale n ^ ρ = (402 : ℝ) ^ ρ *
        (B n (s + 2 * scale n) - B (n+1) (s + 2 * scale n))) :
    ∃ M : ℕ → ℝ, Antitone M ∧ (∀ n, 0 ≤ M n) ∧
      ∀ᶠ n in atTop, 0 ≤ (∫ s in Icc a b, D n s) / scale n ^ ρ ∧
      (∫ s in Icc a b, D n s) / scale n ^ ρ ≤ (402 : ℝ) ^ ρ * (M n - M (n+1)) := by
  refine ⟨fun n => ∫ l in Icc a (b+2), B n l,
    antitone_nat_of_succ_le fun n => integral_mono_ae (ib _) (ib _) (mono n),
    fun n => integral_nonneg_of_ae (pos n), ?_⟩
  filter_upwards [identity] with n hn
  let d := 2 * scale n
  have hd : 0 ≤ d := by unfold d scale; positivity
  have hu : d ≤ 2 := mul_le_of_le_one_right (by norm_num)
    (pow_le_one₀ (by norm_num) (by norm_num))
  have sub : Icc (a+d) (b+d) ⊆ Icc a (b+2) := Icc_subset_Icc (by linarith) (by linarith)
  let F := fun t => B n t - B (n+1) t
  have fi : IntegrableOn F (Icc a (b+2)) := (ib n).sub (ib (n+1))
  have fp : 0 ≤ᵐ[volume.restrict (Icc a (b+2))] F :=
    (mono n).mono fun _ h => sub_nonneg.mpr h
  have tr : (∫ s in Icc a b, F (s + d)) = ∫ s in Icc (a+d) (b+d), F s := by
    rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hab, intervalIntegral.integral_comp_add_right,
      intervalIntegral.integral_of_le (by linarith)]
  have eq : (∫ s in Icc a b, D n s) / scale n ^ ρ =
      (402 : ℝ) ^ ρ * ∫ s in Icc (a+d) (b+d), F s := by
    rw [← integral_div, ← tr, ← integral_const_mul]
    exact integral_congr_ae hn
  rw [eq, ← integral_sub (ib n) (ib (n+1))]
  have hA : 0 ≤ (402 : ℝ)^ρ := by positivity
  exact ⟨mul_nonneg hA (integral_nonneg_of_ae (ae_restrict_of_ae_restrict_of_subset sub fp)),
    mul_le_mul_of_nonneg_left (setIntegral_mono_set fi fp (ae_of_all _ fun _ => @sub _)) hA⟩

theorem criticalFromZoom {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : Ω → ℝ → FiniteMeasure ℝ}
    {α γ ρ : ℝ} (ha : 1 < α) (ha' : α ≤ 2) (hg : 1 / α ≤ γ) (hg' : γ < 1)
    (_hr : 0 < ρ) (_hr' : ρ < 1/2)
    (dim : 1 - 2 * ρ ≤ (3 - α) / (α * (1 - γ)) - 1)
    (right : ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → ContinuousWithinAt (f ω) (Ioi t) t ∧
      ContinuousWithinAt (g ω) (Ioi t) t)
    (meas : MeasurableSet {z : ℝ × Ω | f z.2 z.1 = g z.2 z.1})
    (ig : ∀ᵐ t ∂volume.restrict (Ioi 0), Integrable (fun w => gap (f w t) (g w t)) P)
    (loc : LocallyIntegrableOn (meanGap P f g) (Ioi 0))
    (initial : Tendsto (meanGap P f g) (𝓝[>] 0) (𝓝 0))
    (E : ℕ → ℝ → ℝ → Ω → ℝ)
    (comparison : ∀ n, ∀ᵐ s ∂volume.restrict (Ioi (400 * scale n)),
      (∫ r in Icc (0 : ℝ) 1, meanGap P f g (s + scale n * r) -
        Real.exp (scale n * r / 2) * meanGap P f g s) ≤
        scale n ^ ((3 - α) / (2 * (α - α * γ))) * spatialError P E n s)
    (zoom : ∀ a b : ℝ, 0 < a → a < b →
      ∃ (D : ℕ → ℝ → ℝ → ℝ) (B : ℕ → ℝ → ℝ) (C : ℝ), 0 < C ∧
        (∀ n, IntegrableOn (B n) (Icc a (b+2))) ∧
        (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), 0 ≤ B n l) ∧
        (∀ n, ∀ᵐ l ∂volume.restrict (Icc a (b+2)), B (n+1) l ≤ B n l) ∧
        (∀ᶠ n in atTop, ∀ᵐ s ∂volume.restrict (Icc a b),
          (∫ x, weight x * D n s x) / scale n ^ ρ = (402 : ℝ) ^ ρ *
            (B n (s + 2 * scale n) - B (n+1) (s + 2 * scale n))) ∧
        ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, ∀ᶠ n in atTop,
          IntegrableOn (fun s => ∫ x, weight x * D n s x) (Icc a b) ∧
          AEStronglyMeasurable (spatialError P E n) (volume.restrict (Icc a b)) ∧
          ∀ᵐ s ∂volume.restrict (Icc a b), Integrable (fun x => weight x * D n s x) ∧
            AEStronglyMeasurable (fun x => weight x * ∫ w, max (E n s x w) 0 ∂P) volume ∧
            ∀ᵐ x, (∫ w, max (E n s x w) 0 ∂P) ≤ ε * C * scale n ^ ρ + K * D n s x) :
    ∀ᵐ ω ∂P, ∀ t, 0 ≤ t → f ω t = g ω t := by
  refine criticalPair ha ha' hg hg' _hr _hr' dim right meas ig loc initial E comparison ?_
  intro a b ha hab
  obtain ⟨D, B, C, hc, ib, pb, mono, ident, est⟩ := zoom a b ha hab
  obtain ⟨M, hm, hp, tel⟩ := defectTransport (D := fun n s => ∫ x, weight x * D n s x)
    hab.le ib pb mono ident
  exact spatialToTime hc hm hp tel est


theorem measurableSupportHit {Ω : Type*} [MeasurableSpace Ω] {B : Ω → Measure ℝ}
    (hb : Measurable B) (u v : ℝ) :
    MeasurableSet {w | ((B w).support ∩ Ioo u v).Nonempty} := by
  have eq : {w | ((B w).support ∩ Ioo u v).Nonempty} = {w | 0 < B w (Ioo u v)} := by
    ext w
    constructor
    · rintro ⟨x, hx, hi⟩
      exact (mem_support_iff_forall x).mp hx _ (isOpen_Ioo.mem_nhds hi)
    intro h
    obtain ⟨x, hu, hx⟩ := exists_mem_of_measure_ne_zero_of_ae
      (show 0 < B w (Ioo u v) from h).ne'
      (ae_restrict_of_ae (show ∀ᵐ x ∂B w, x ∈ (B w).support from support_mem_ae))
    exact ⟨x, hx, hu⟩
  rw [eq]
  exact measurableSet_lt measurable_const ((Measure.measurable_coe measurableSet_Ioo).comp hb)

/-- No simultaneous measurability of all frontier hits is required. -/
theorem frontierDimension {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (u : Ω → ℝ → ℝ)
    (B : Ω → Measure ℝ) (hb : Measurable B)
    {ρ T C M : ℝ} (hρ : 0 < ρ) (hu : ρ < 1/2) (ht : 0 < T)
    (hc : 0 ≤ C) (V : ℝ → ℝ) (hv : ∀ x, V x ≤ M)
    (hit : ∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
      P.real {w | (frontier {y | u w y = 0} ∩ Ioo (x-r) (x+r)).Nonempty} ≤
        C * (r ^ 2 / T) ^ ρ * V x)
    (support : ∀ᵐ w ∂P, IsLocallyFiniteMeasure (B w) ∧
      (B w).support = frontier {y | u w y = 0})
    (energy : ∀ s : ℝ, 0 < s → s < 1 - 2 * ρ → ∀ a b : ℝ, ∀ᵐ w ∂P,
      (∫⁻ x in Icc a b, ∫⁻ y in Icc a b, (edist x y ^ s)⁻¹ ∂B w ∂B w) < ∞) :
    ∀ᵐ w ∂P, ∀ I : Set ℝ, IsOpen I → (frontier {y | u w y = 0} ∩ I).Nonempty →
      dimH (frontier {y | u w y = 0} ∩ I) = ENNReal.ofReal (1 - 2 * ρ) := by
  have hh : ∀ x r : ℝ, 0 < r → r ≤ Real.sqrt T →
      P.real {w | ((B w).support ∩ Ioo (x-r) (x+r)).Nonempty} ≤
        C * M / T ^ ρ * r ^ (2 * ρ) := by
    intro x r hr hr'
    refine le_trans (le_of_eq (measureReal_congr ?_)) (hitScaling ht hr hc (hv x) (hit x r hr hr'))
    filter_upwards [support] with w hw
    simp [hw.2]
  filter_upwards [boundaryDimension P (fun w => (B w).support) B
    (fun _ => isClosed_support) (measurableSupportHit hb) hρ hu ht hh
    (support.mono fun _ h => ⟨h.1, rfl⟩) energy, support] with w hd hs
  rwa [← hs.2]

end CriticalGeometry
