import L14Increment.WhiteCompoundAux

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment.WhiteCompoundAux
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {a : Index}

theorem simple_meas (D : MarkedPRM a P F) (B : Window a) (f : SimpleFunc Point ℝ) :
    AEMeasurable (SWin D B f) P := by
  have h (r : f.range) : Measurable (fun ω => (r:ℝ)*D.compensated (fiberWindow B f r) ω) := by
    unfold MarkedPRM.compensated
    apply measurable_const.mul
    exact ((measurable_of_countable (fun n : ℕ => (n:ℝ))).comp
      (D.measurable _)).sub measurable_const
  exact (Finset.measurable_sum _ fun r _ => h r).aemeasurable.congr (simple_sum D B f).symm

def appr (f : Point → ℝ) (hf : Measurable f) (n : ℕ) : SimpleFunc Point ℝ :=
  SimpleFunc.approxOn f hf (univ : Set ℝ) 0 (by simp) n

theorem appr_bound {f : Point → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (n : ℕ) (x : Point) : ‖appr f hf n x‖ ≤ 2*M := by
  exact (SimpleFunc.norm_approxOn_zero_le hf (s:=univ) (by simp) x n).trans
    (by linarith [hM x])

theorem appr_lim {f : Point → ℝ} (hf : Measurable f) (x : Point) :
    Tendsto (fun n => appr f hf n x) atTop (𝓝 (f x)) :=
  SimpleFunc.tendsto_approxOn hf (s:=univ) (by simp) (by simp)

theorem appr_int {f : Point → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (μ : Measure Point) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ x, appr f hf n x ∂μ) atTop (𝓝 (∫ x, f x ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2*M)
  · exact Eventually.of_forall fun n => (appr f hf n).measurable.aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ (appr_bound hf hM n)
  · exact integrable_const _
  · exact ae_of_all _ (appr_lim hf)

theorem appr_cumulant {f : Point → ℝ} (hf : Measurable f) {M : ℝ}
    (hM : ∀ x, ‖f x‖ ≤ M) (μ : Measure Point) [IsFiniteMeasure μ] (t : ℝ) :
    Tendsto (fun n => ∫ x, cumulant t (appr f hf n x) ∂μ) atTop
      (𝓝 (∫ x, cumulant t (f x) ∂μ)) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => 2 + |t| * (2*M))
  · exact Eventually.of_forall fun n =>
      ((cumulant_cont t).measurable.comp (appr f hf n).measurable).aestronglyMeasurable
  · exact Eventually.of_forall fun n => ae_of_all _ fun x =>
      (cumulant_bound t _).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (by simpa [Real.norm_eq_abs] using appr_bound hf hM n x) (abs_nonneg t)) _)
  · exact integrable_const _
  · exact ae_of_all _ fun x => (cumulant_cont t).continuousAt.tendsto.comp (appr_lim hf x)

/-- Exact characteristic function of a bounded measurable deterministic physical
tag on one finite intensity window, on the original random measure. -/
theorem bounded_cf (D : MarkedPRM a P F) (B : Window a) {f : Point → ℝ}
    (hf : Measurable f) {M : ℝ} (hM : ∀ x, ‖f x‖ ≤ M) (t : ℝ) :
    charFun (P.map (SWin D B f)) t =
      Complex.exp (∫ x in B.carrier, cumulant t (f x) ∂intensity a) := by
  have : IsFiniteMeasure ((intensity a).restrict B.carrier) :=
    ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter]; exact lt_top_iff_ne_top.mpr B.finite⟩
  have hconv : ∀ᵐ ω ∂P, Tendsto (fun n => SWin D B (appr f hf n) ω) atTop
      (𝓝 (SWin D B f ω)) := by
    filter_upwards [D.version B] with ω hB
    let : IsFiniteMeasure ((D.N ω).restrict B.carrier) :=
      ⟨by rw [Measure.restrict_apply MeasurableSet.univ,univ_inter,hB]; exact ENNReal.natCast_lt_top _⟩
    exact (appr_int hf hM ((D.N ω).restrict B.carrier)).sub
      (appr_int hf hM ((intensity a).restrict B.carrier))
  have hm (n : ℕ) : AEMeasurable (SWin D B (appr f hf n)) P := simple_meas D B _
  have hl := aemeasurable_of_tendsto_metrizable_ae atTop hm hconv
  have hchar {g : Ω → ℝ} (hg : AEMeasurable g P) :
      charFun (P.map g) t = ∫ ω, phase t (g ω) ∂P := by
    rw [charFun_apply_real]
    simp only [phase,Complex.ofReal_mul]
    exact integral_map hg (by fun_prop)
  have hc₁ : Tendsto (fun n => charFun (P.map (SWin D B (appr f hf n))) t) atTop
      (𝓝 (charFun (P.map (SWin D B f)) t)) := by
    simp_rw [hchar (hm _),hchar hl]
    apply tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    · exact Eventually.of_forall fun n =>
        ((phase_cont t).measurable.comp_aemeasurable (hm n)).aestronglyMeasurable
    · exact Eventually.of_forall fun n => ae_of_all _ fun ω => le_of_eq (phase_norm _ _)
    · exact integrable_const _
    · filter_upwards [hconv] with ω hω
      exact (phase_cont t).continuousAt.tendsto.comp hω
  have hc₂ : Tendsto (fun n => charFun (P.map (SWin D B (appr f hf n))) t) atTop
      (𝓝 (Complex.exp (∫ x in B.carrier, cumulant t (f x) ∂intensity a))) := by
    simp_rw [simple_cf]
    exact Complex.continuous_exp.continuousAt.tendsto.comp
      (appr_cumulant hf hM ((intensity a).restrict B.carrier) t)
  exact tendsto_nhds_unique hc₁ hc₂

#print axioms bounded_cf
end SHEUnified.L14Increment.WhiteCompoundAux
