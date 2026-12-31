import Weighted.Compose
import Joint.Smooth
open MeasureTheory Set Filter Unified SHEClosed.Joint SHEClosed.Conditional
open scoped ENNReal NNReal Topology CompactlySupported
noncomputable section
namespace SHEClosed.Weighted

theorem finite_of_cutoffs (ν : Measure ℝ) (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (hi : ∀ n, Integrable (cutoff n) ν) {M : ℝ}
    (ht : Tendsto (fun n => ∫ x, cutoff (k n) x ∂ν) atTop (𝓝 M)) :
    IsFiniteMeasure ν ∧ ν.real univ = M := by
  let g := fun n x => ENNReal.ofReal (cutoff (k n) x)
  have hlim (x : ℝ) : Tendsto (fun n => g n x) atTop (𝓝 1) := by
    simpa [g,Function.comp_def] using (ENNReal.continuous_ofReal.tendsto _).comp ((cutoff_spec.2.2.1 x).comp hk)
  have hl : Tendsto (fun n => ∫⁻ x, g n x ∂ν) atTop (𝓝 (ENNReal.ofReal M)) := by
    refine ((ENNReal.continuous_ofReal.tendsto _).comp ht).congr (fun n => ?_)
    exact ofReal_integral_eq_lintegral_ofReal (hi _) (ae_of_all _ (fun x => (cutoff_spec.2.1 _ x).1))
  have hb := lintegral_liminf_le (μ:=ν) (f:=g) (u:=atTop)
    (fun n => (cutoff (k n)).continuous.measurable.ennreal_ofReal)
  simp_rw [(hlim _).liminf_eq,hl.liminf_eq,lintegral_const,one_mul] at hb
  have hf : IsFiniteMeasure ν := ⟨lt_of_le_of_lt hb ENNReal.ofReal_lt_top⟩
  exact ⟨hf,tendsto_nhds_unique ((cutoff_initial ⟨ν,hf⟩).comp hk) ht⟩

variable {Ω : Type*} [m : MeasurableSpace Ω]

def finitePart (ν : Measure ℝ) : FiniteMeasure ℝ := by
  classical
  exact if h : IsFiniteMeasure ν then ⟨ν,h⟩ else 0

theorem finitePart_eq {ν : Measure ℝ} (h : IsFiniteMeasure ν) :
    (finitePart ν).toMeasure = ν := by simp [finitePart,h]

theorem measurable_finitePart : Measurable finitePart := by
  apply Measurable.subtype_mk
  have he : (fun ν => (finitePart ν).toMeasure) =
      {ν : Measure ℝ | IsFiniteMeasure ν}.indicator id := by
    ext ν : 1
    by_cases h : IsFiniteMeasure ν <;> simp [finitePart,h]
  change Measurable (fun ν => (finitePart ν).toMeasure)
  rw [he]
  exact measurable_id.indicator FiniteMeasure.measurableSet_isFiniteMeasure

theorem measurable_density (F : Filtration ℝ≥0 m) (u : Paths.Field Ω)
    (hu : Paths.PredictableField F.predictable u) :
    Measurable (fun p : Ω × ℝ => Paths.densityMeasure (u p.2.toNNReal p.1)) := by
  apply Measure.measurable_of_measurable_coe
  intro s hs
  simp only [Paths.densityMeasure,withDensity_apply _ hs]
  have h : Measurable (fun p : (Ω × ℝ) × ℝ => u p.1.2.toNNReal p.1.1 p.2) :=
    (field_measurable F hu).comp
      (show Measurable (fun p : (Ω × ℝ) × ℝ => (p.1.1,p.1.2,p.2)) by fun_prop)
  exact h.coe_nnreal_ennreal.lintegral_prod_right'

theorem recover_from_tests (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (u : Paths.Field Ω)
    (hu : Paths.PredictableField G.predictable u)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → (C_c(ℝ,ℝ)) → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω))
    (hy : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, IsCadlag (Y ω f))
    (hyv : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      Integrable f (Paths.densityMeasure (u s.toNNReal ω)) ∧
        (∫ x, f x ∂(Paths.densityMeasure (u s.toNNReal ω))) = Y ω f s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ t, Measurable[G t] (fun ω => Y ω f t))
    (control : CutoffControl P (fun n ω => Y ω (cutoff n)) M)
    (μ : FiniteMeasure ℝ) (α : ℝ)
    (hi : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Y ω f 0 = ∫ x, f x ∂μ)
    (hg : α = 2 → (∀ᵐ ω ∂P, Continuous (M ω)) ∧
      ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Continuous (Y ω f))
    :
    ∃ X : Paths.Process Ω, Adapted G X ∧ (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = M ω t) ∧
      (∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        ∀ᵐ ω ∂P, ∀ t, (∫ x, f x ∂(X t ω)) = Y ω f t) ∧
      Paths.RepresentsLeft P X u ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z u → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  let v := fun ω t => finitePart (Paths.densityMeasure (u t ω))
  obtain ⟨k,hk,hs⟩ := cutoff_subsequence P (fun n ω => Y ω (cutoff n)) M (by
    intro T
    obtain ⟨D,A,N,C,d,a,hd,ha,he,ht⟩ := control T
    exact cutoff_in_probability P _ M T D A N C d a hd ha he ht)
  have hf : ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      IsFiniteMeasure (Paths.densityMeasure (u s.toNNReal ω)) ∧
      (Paths.densityMeasure (u s.toNNReal ω)).real univ = M ω s.toNNReal := by
    filter_upwards [hs,ae_all_iff.mpr (fun n => hyv _ (cutoff_spec.1 n))] with ω h h'
    filter_upwards [ae_all_iff.mpr h'] with s hval
    apply finite_of_cutoffs _ k hk (fun n => (hval n).1)
    apply Metric.tendsto_nhds.mpr
    intro ε he
    filter_upwards [h s.toNNReal ε he] with n hn
    rw [(hval (k n)).2]
    exact hn _ le_rfl
  refine recover_smooth P G v M Y hm hy ?_ ?_ ham hay control μ α u hi hg
    (measurable_finitePart.comp (measurable_density G u hu)) ?_
  · filter_upwards [hf] with ω h
    filter_upwards [h] with s hs
    exact (congrArg (fun ν : Measure ℝ => ν.real univ) (finitePart_eq hs.1)).trans hs.2
  · intro f h
    filter_upwards [hf,hyv f h] with ω a b
    filter_upwards [a,b] with s ha hb
    unfold v
    rw [finitePart_eq ha.1]
    exact hb.2
  · have hm := measurable_density G u hu
    have he : ∀ᵐ p ∂P.prod (volume.restrict (Ioi (0 : ℝ))),
        IsFiniteMeasure (Paths.densityMeasure (u p.2.toNNReal p.1)) := by
      apply (Measure.ae_prod_iff_ae_ae _).mpr
      · exact hf.mono fun _ h => h.mono fun _ a => a.1
      · exact hm FiniteMeasure.measurableSet_isFiniteMeasure
    filter_upwards [he] with p h using finitePart_eq h

def CappedWindows (P : Measure Ω) (N : ℕ → Ω → ℝ≥0 → ℝ) (b : Ω → ℝ × ℝ → ℝ)
    (a : ℝ) (K : ℝ≥0∞) :=
  ∀ (T : ℝ≥0) (n : ℕ) (η : ℝ), 0 < η → ∃ Y A : Ω → ℝ≥0∞,
    Measurable Y ∧ Measurable A ∧
    (∀ᵐ ω ∂P, A ω ≤ ENNReal.ofReal η ^ a) ∧
    (∀ᵐ ω ∂P, tailNorm T a b n ω < η → ∀ t ≤ T, ENNReal.ofReal |N n ω t| ≤ Y ω) ∧
    WindowInputs P {univ} Y A a 1 K

theorem tail_of_capped (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ → Ω → ℝ≥0 → ℝ} {b : Ω → ℝ × ℝ → ℝ} {a : ℝ} {K : ℝ≥0∞}
    (ha : 0 < a) (hk : K ≠ ⊤) (hw : CappedWindows P N b a K)
    (T : ℝ≥0) (n : ℕ) (δ η : ℝ) (hd : 0 < δ) (he : 0 < η) :
    P {ω | ∃ t ≤ T, δ < |N n ω t|} ≤
      P {ω | η ≤ tailNorm T a b n ω} + ENNReal.ofReal (K.toReal * η / δ) := by
  obtain ⟨Y,A,hy,hm,hcap,hdom,h⟩ := hw T n η he
  have hb := window_total hy hm h
  simp only [ENNReal.rpow_one] at hb
  have hc : (∫⁻ ω, A ω ^ (1/a : ℝ) ∂P) ≤ ENNReal.ofReal η := by
    apply le_trans _ (show (∫⁻ _ : Ω, ENNReal.ofReal η ∂P) ≤ ENNReal.ofReal η by simp)
    apply lintegral_mono_ae
    filter_upwards [hcap] with ω hw'
    apply (ENNReal.rpow_le_rpow hw' (show 0 ≤ 1/a by positivity)).trans
    rw [← ENNReal.rpow_mul, mul_one_div_cancel ha.ne', ENNReal.rpow_one]
  apply le_trans _ (add_le_add le_rfl (show P {ω | ENNReal.ofReal δ ≤ Y ω} ≤ _ from ?_))
  · apply le_trans _ (measure_union_le _ _)
    apply measure_mono_ae
    filter_upwards [hdom] with ω hω
    rintro ⟨t,ht,ht'⟩
    by_cases hη : η ≤ tailNorm T a b n ω
    · exact Or.inl hη
    · exact Or.inr ((ENNReal.ofReal_le_ofReal ht'.le).trans (hω (lt_of_not_ge hη) t ht))
  · rw [ENNReal.ofReal_div_of_pos hd, ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hk]
    exact (meas_ge_le_lintegral_div hy.aemeasurable (ENNReal.ofReal_pos.mpr hd).ne'
      ENNReal.ofReal_ne_top).trans (ENNReal.div_le_div_right (hb.trans (mul_le_mul_right hc _)) _)

theorem recover_of_windows (P : Measure Ω) [IsProbabilityMeasure P] (G : Filtration ℝ≥0 m)
    [G.IsComplete P] (u : Paths.Field Ω)
    (hu : Paths.PredictableField G.predictable u)
    (M : Ω → ℝ≥0 → ℝ) (Y : Ω → (C_c(ℝ,ℝ)) → ℝ≥0 → ℝ)
    (hm : ∀ᵐ ω ∂P, IsCadlag (M ω))
    (hy : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, IsCadlag (Y ω f))
    (hyv : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ᵐ s ∂volume.restrict (Ioi (0 : ℝ)),
      Integrable f (Paths.densityMeasure (u s.toNNReal ω)) ∧
        (∫ x, f x ∂(Paths.densityMeasure (u s.toNNReal ω))) = Y ω f s.toNNReal)
    (ham : ∀ t, Measurable[G t] (fun ω => M ω t))
    (hay : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ t, Measurable[G t] (fun ω => Y ω f t))
    (μ : FiniteMeasure ℝ) (α : ℝ) (ha : 0 < α)
    (b : Ω → ℝ × ℝ → ℝ) (hb : Measurable (Function.uncurry b))
    (hint : ∀ T, ∀ᵐ ω ∂P, Integrable (fun p => (field u ω p : ℝ)) (horizon T) ∧
      Integrable (fun p => |b ω p|^α) (horizon T))
    (J : (ℝ → ℝ) → Ω → ℝ≥0 → ℝ)
    (hzero : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, J f ω 0 = 0)
    (mass : ∀ᵐ ω ∂P, ∀ t, M ω t = μ.toMeasure.real univ + J (fun _ => 1) ω t)
    (weak : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ t,
      Y ω f t = (∫ x, f x ∂μ) +
        1/2 * (∫ p, (field u ω p : ℝ) * deriv (deriv f) p.2 ∂horizon t) + J f ω t)
    (K : ℝ≥0∞) (hk : K ≠ ⊤)
    (caps : CappedWindows P (fun n ω t => J (cutoff n) ω t - J (fun _ => 1) ω t) b α K)
    (hg : α = 2 → (∀ᵐ ω ∂P, Continuous (M ω)) ∧
      ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Continuous (Y ω f))
    :
    ∃ X : Paths.Process Ω, Adapted G X ∧ (∀ᵐ ω ∂P, X 0 ω = μ) ∧
      (∀ ω, IsCadlag (fun t => X t ω)) ∧
      (α = 2 → ∀ᵐ ω ∂P, Continuous (fun t => X t ω)) ∧
      (∀ᵐ ω ∂P, ∀ t, (X t ω).toMeasure.real univ = M ω t) ∧
      (∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f →
        ∀ᵐ ω ∂P, ∀ t, (∫ x, f x ∂(X t ω)) = Y ω f t) ∧
      (∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, ∀ t,
        (∫ x, f x ∂(X t ω)) = (∫ x, f x ∂μ) +
          1/2 * (∫ p, (field u ω p : ℝ) * deriv (deriv f) p.2 ∂horizon t) + J f ω t) ∧
      Paths.RepresentsLeft P X u ∧
      ∀ Z : Paths.Process Ω, (∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω)) →
        Paths.RepresentsLeft P Z u → ∀ᵐ ω ∂P, ∀ t, X t ω = Z t ω := by
  have control : CutoffControl P (fun n ω => Y ω (cutoff n)) M := by
    refine control_of_decomposition P μ _ M α ha (fun ω p => (field u ω p : ℝ)) b
      (field_measurable G hu).coe_nnreal_real hb hint _ ?_ _ (tail_of_capped P ha hk caps)
    intro n
    filter_upwards [mass,weak _ (cutoff_spec.1 n)] with ω h h'
    intro t
    rw [h t,h' t]
    ring
  have hi : ∀ f : C_c(ℝ,ℝ), ContDiff ℝ (↑(⊤ : ℕ∞)) f → ∀ᵐ ω ∂P, Y ω f 0 = ∫ x, f x ∂μ := by
    intro f hf
    filter_upwards [weak f hf,hzero f hf] with ω h h'
    simp [h 0,h',horizon]
  obtain ⟨X,had,h0,hc,hg',hm',ht,hl,huniq⟩ := recover_from_tests P G u hu M Y hm hy hyv ham hay
    control μ α hi hg
  refine ⟨X,had,h0,hc,hg',hm',ht,?_,hl,huniq⟩
  intro f hf
  filter_upwards [ht f hf,weak f hf] with ω h h' using fun t => (h t).trans (h' t)
end SHEClosed.Weighted
