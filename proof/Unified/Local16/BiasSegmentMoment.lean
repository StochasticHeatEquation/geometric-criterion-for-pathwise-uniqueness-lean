import Unified.Local16.BiasSegmentInput
open MeasureTheory ProbabilityTheory Set Filter Topology Real
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {Q : Measure Ω} [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω} {J : ℕ} {k c K e : ℝ}
    {A : ℝ≥0 → Ω → ℝ}

theorem mean_of_square_event {f : Ω → ℝ} {G : MeasurableSpace Ω} (hG : G ≤ m)
    (mf : Measurable[m] f) (nn : ∀ w, 0 ≤ f w) {D : ℝ≥0∞} (hD : D ≠ ∞)
    (mom : ∀ E : Set Ω, MeasurableSet[G] E → ∫⁻ w in E, ENNReal.ofReal ((f w)^2) ∂Q ≤ D*Q E) :
    MemLp f 2 Q ∧ (∫ w, (f w)^2 ∂Q) ≤ D.toReal ∧
      (∀ᵐ w ∂Q, 0 ≤ Q[f | G] w ∧ Q[f | G] w ≤ 1+D.toReal) := by
  have huniv := mom univ MeasurableSet.univ
  rw [Measure.restrict_univ,measure_univ,mul_one] at huniv
  have hi := (lintegral_ofReal_ne_top_iff_integrable (mf.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun w => sq_nonneg (f w))).mp (lt_of_le_of_lt huniv (lt_top_iff_ne_top.mpr hD)).ne
  have hp := (memLp_two_iff_integrable_sq mf.aestronglyMeasurable).mpr hi
  have hi' := hp.integrable (by norm_num)
  have realMom (E : Set Ω) (hE : MeasurableSet[G] E) :
      ∫ w in E, (f w)^2 ∂Q ≤ D.toReal*Q.real E := by
    have h := mom E hE
    rw [← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_of_all _ fun w => sq_nonneg (f w))] at h
    have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top hD (measure_ne_top Q E)) h
    rw [ENNReal.toReal_ofReal (integral_nonneg fun w => sq_nonneg (f w)),ENNReal.toReal_mul] at hh
    exact hh
  refine ⟨hp,by simpa using realMom univ MeasurableSet.univ,?_⟩
  have hm : StronglyMeasurable[G] Q[f | G] := stronglyMeasurable_condExp
  have hb : Q[f | G] ≤ᵐ[Q.trim hG] fun _ => 1+D.toReal := by
    apply ae_le_of_forall_setIntegral_le (integrable_condExp.trim hG hm) (integrable_const _)
    intro E hE _
    rw [← setIntegral_trim (μ := Q) hG hm hE,← setIntegral_trim (μ := Q) hG (stronglyMeasurable_const (b := 1+D.toReal)) hE,
      setIntegral_condExp hG hi' hE,setIntegral_const,smul_eq_mul]
    calc
      _ ≤ ∫ w in E, (1+(f w)^2) ∂Q := integral_mono hi'.integrableOn ((integrable_const _).add hi.integrableOn) (fun w => by nlinarith [sq_nonneg (f w-1)])
      _ = Q.real E + ∫ w in E, (f w)^2 ∂Q := by rw [integral_add (integrable_const _) hi.integrableOn,setIntegral_const,smul_eq_mul,mul_one]
      _ ≤ _ := by linarith [realMom E hE]
  filter_upwards [condExp_nonneg (m := G) (ae_of_all Q nn),ae_le_of_ae_le_trim hb] with w h₁ h₂
  exact ⟨h₁,h₂⟩

def segmentPower (Y : Paths.Process Ω) (A : ℝ≥0 → Ω → ℝ) (J : ℕ) (k c K e : ℝ) (l : ℕ) (w : Ω) :=
  (segmentFactor Y A J k c K l w).toReal^(2*e)

theorem segment_power_moments {D : ℝ≥0∞} (hD : D ≠ ∞) (he : 0 < e)
    (inp : SegmentFourthInput Q F Y A J k c K e D) {l : ℕ} (hl : 1 ≤ l) (hJ : l ≤ J) :
    MemLp (segmentPower Y A J k c K e l) 2 Q ∧
      (∫ w, (segmentPower Y A J k c K e l w)^2 ∂Q) ≤ D.toReal ∧
      (∀ᵐ w ∂Q, 0 ≤ Q[segmentPower Y A J k c K e l | F (prefixTime J l)] w ∧
        Q[segmentPower Y A J k c K e l | F (prefixTime J l)] w ≤ 1+D.toReal) ∧
      ∀ᵐ w ∂Q, segmentFactor Y A J k c K l w ≠ ∞ := by
  let f := segmentFactor Y A J k c K l
  let g := segmentPower Y A J k c K e l
  have mf : Measurable f := (inp.1 l hl hJ).mono (F.le _) le_rfl
  have mg : Measurable g := mf.ennreal_toReal.pow_const _
  have h := inp.2 l hl hJ univ MeasurableSet.univ
  rw [Measure.restrict_univ,measure_univ,mul_one] at h
  have fin : ∀ᵐ w ∂Q, f w ≠ ∞ := by
    filter_upwards [ae_lt_top' (mf.pow_const (4*e)).aemeasurable (lt_of_le_of_lt h (lt_top_iff_ne_top.mpr hD)).ne] with w hw
    intro e'
    rw [e',ENNReal.top_rpow_of_pos (by positivity)] at hw
    exact hw.false
  have mom (G : Set Ω) (hG : MeasurableSet[F (prefixTime J l)] G) :
      ∫⁻ w in G, ENNReal.ofReal ((g w)^2) ∂Q ≤ D*Q G := by
    refine (lintegral_congr_ae ?_).trans_le (inp.2 l hl hJ G hG)
    filter_upwards [ae_restrict_of_ae fin] with w hw
    change ENNReal.ofReal (((f w).toReal^(2*e))^2) = f w^(4*e)
    rw [ENNReal.ofReal_pow (Real.rpow_nonneg ENNReal.toReal_nonneg _),
      ← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by positivity),ENNReal.ofReal_toReal hw,
      ← ENNReal.rpow_two,← ENNReal.rpow_mul,show 2*e*2=4*e by ring]
  obtain ⟨hp,hs,hm⟩ := mean_of_square_event (F.le (prefixTime J l)) mg (fun w => Real.rpow_nonneg ENNReal.toReal_nonneg _) hD mom
  exact ⟨hp,hs,hm,fin⟩

end Unified.Local16
#print axioms Unified.Local16.segment_power_moments
