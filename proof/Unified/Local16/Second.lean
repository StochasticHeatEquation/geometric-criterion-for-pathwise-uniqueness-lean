import Unified.Local16.Likelihood

/-! The conditional L² cost of the change of law, also for a random initial
state. Fatou's lemma is applied on each original past event separately. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]

namespace Signed

theorem second {D : MarkedPRM a P F} {g : Ω × Point → ℝ} {M K : ℝ}
    {I : ℝ≥0 → Ω → ℝ} (hi : Compensated D g I) (hb : ∀ z, |g z| ≤ M) {t : ℝ≥0}
    (hc : ∀ᵐ ω ∂P, Budget a g t ω K) {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    IntegrableOn (fun ω => Laplace.density a g I t ω ^ 2) E P ∧
    (∫ ω in E, Laplace.density a g I t ω ^ 2 ∂P) ≤ Real.exp K * P.real E := by
  let u := restrictKernel a M g
  let f := fun n => Laplace.density a (u n) (D.value (u n)) t
  let z := Laplace.density a g I t
  have hu : Approx a F g u := approx a M hi.predictable
  have he (n) : (∫⁻ ω in E, ENNReal.ofReal (f n ω ^ 2) ∂P) ≤
      ENNReal.ofReal (Real.exp K * P.real E) := by
    let v := fun p => 2 * u n p
    let w := Laplace.density a v (D.value v) t
    have hw := finite D (twice_window (hu.finite n))
    have hw' : IntegrableOn w E P := (hw.1.integrable t).integrableOn
    have hm : (∫ ω in E, w ω ∂P) = P.real E := hw.2 t E hE
    calc
      _ ≤ ∫⁻ ω in E, ENNReal.ofReal (Real.exp K * w ω) ∂P := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_of_ae hc] with ω hω
        exact ENNReal.ofReal_le_ofReal ((hω.restrict hi.predictable hb n).square D)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal (hw'.const_mul (Real.exp K))
          (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
          integral_const_mul, hm]
  obtain ⟨ns,_,hns⟩ := (limit hi hb hc).2.1.exists_seq_tendsto_ae
  let V := fun n ω => ENNReal.ofReal (f (ns n) ω ^ 2)
  have hv (n) : Measurable (V n) :=
    (((density_meas D (hu.finite (ns n)) t).mono (F.le t) le_rfl).pow_const
      (2 : ℕ)).ennreal_ofReal
  have hh : (∫⁻ ω in E, ENNReal.ofReal (z ω ^ 2) ∂P) ≤
      ENNReal.ofReal (Real.exp K * P.real E) := by
    calc
      _ = ∫⁻ ω in E, liminf (fun n => V n ω) atTop ∂P := by
        apply lintegral_congr_ae
        filter_upwards [ae_restrict_of_ae hns] with ω hω
        exact (ENNReal.tendsto_ofReal (hω.pow 2)).liminf_eq.symm
      _ ≤ _ := (lintegral_liminf_le hv).trans ((liminf_le_limsup).trans
        (limsup_le_of_le (h := Eventually.of_forall fun n => he (ns n))))
  have hz : Measurable z := (hi.laplace_adapted t).mono (F.le t) le_rfl
  have hp : 0 ≤ᵐ[P.restrict E] fun ω => z ω ^ 2 := ae_of_all _ fun _ => sq_nonneg _
  have hint : IntegrableOn (fun ω => z ω ^ 2) E P :=
    ⟨(hz.pow_const (2 : ℕ)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hp).mpr (hh.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hint, ?_⟩
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.exp_pos _).le
    measureReal_nonneg)).mp ((ofReal_integral_eq_lintegral_ofReal hint hp).le.trans hh)

end Signed

namespace Control
variable (c : Control a) {l : ℝ} {u : Paths.Field Ω}
  (D : MarkedPRM a P F) (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)

theorem likelihood_second_initial (t : ℝ≥0) {E : Set Ω} (hE : MeasurableSet[F 0] E) :
    IntegrableOn (fun ω => c.likelihood D hl hu hb t ω ^ 2) E P ∧
    (∫ ω in E, c.likelihood D hl hu hb t ω ^ 2 ∂P) ≤
      Real.exp ((t : ℝ) * c.cap l) * P.real E :=
  Signed.second (c.logIntegral_spec D hl hu hb) (c.kernel_le hb)
    (ae_of_all _ (c.budget hl hu hb t)) hE

theorem likelihood_second (t : ℝ≥0) :
    Integrable (fun ω => c.likelihood D hl hu hb t ω ^ 2) P ∧
    (∫ ω, c.likelihood D hl hu hb t ω ^ 2 ∂P) ≤ Real.exp ((t : ℝ) * c.cap l) := by
  simpa using c.likelihood_second_initial D hl hu hb t MeasurableSet.univ

end Control
end Unified.Local16
