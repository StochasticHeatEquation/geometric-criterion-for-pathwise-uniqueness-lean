import DotBias6.Projection
import Unified.RenewPRMBase
import Unified.Local16.LogStop

/-! Predictable testing on the union of closed stochastic intervals.
The jump equation is used under P and only on the positive left support.
Only exhaustion of the intervals is needed under the tilted probability. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Local16.Bias
open scoped NNReal ENNReal
noncomputable section
namespace DotBias6

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {Z : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}
  {τ : ℕ → Ω → ℝ≥0} {b : Ω × Point → ℝ}

def covered (Z : ℝ≥0 → Ω → ℝ) (τ : ℕ → Ω → ℝ≥0) : Set (Ω × Point) :=
  {z | 0 < leftWeight Z z ∧ ∃ n, 0 < z.2.1 ∧ z.2.1 ≤ τ n z.1}

theorem covered_pred (ha : Adapted F Z)
    (ht : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0))) :
    Unified.Shift.predSet F (covered Z τ) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h (n : ℕ) : MeasurableSet
      {z : (ℝ≥0 × Ω) × ℝ × ℝ | 0 < z.1.1 ∧ z.1.1 ≤ τ n z.1.2} := by
    have he := SheTheorem.predictable_stochasticInterval (ht n)
    simp only [WithTop.coe_le_coe] at he
    exact measurable_fst he
  change MeasurableSet {z : (ℝ≥0 × Ω) × ℝ × ℝ |
    0 < leftWeight Z (z.1.2,z.1.1,z.2) ∧ ∃ n, 0 < z.1.1 ∧ z.1.1 ≤ τ n z.1.2}
  rw [setOf_and,setOf_exists]
  exact (measurableSet_lt measurable_const (leftWeight_pred ha)).inter
    (MeasurableSet.iUnion h)

variable (D : MarkedPRM a P F) [F.IsComplete P]

theorem covered_test (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (ht : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)))
    (hex : ∀ᵐ ω ∂law P Z T, ∀ t < T, ∃ n, t ≤ τ n ω)
    (hj : ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      (∃ n, p.1 ≤ τ n ω) → 0 < Function.leftLim (fun t => Z t ω) p.1 →
        Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 * b (ω,p))
    (hb : MarkedPredictable F b) (w : Test a F) :
    (∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (w.k (ω,p)) ∂D.N ω ∂law P Z T) =
      ∫⁻ ω, ∫⁻ p in before T, ENNReal.ofReal (b (ω,p) * w.k (ω,p))
        ∂intensity a ∂law P Z T := by
  classical
  have ha : Adapted F Z := fun t => (hm.1 t).measurable
  have he := covered_pred ha ht
  let v := w.guard he.ind
  have hyv (z) (hz : z ∈ covered Z τ) : v.k z = w.k z := by
    simp [v,Test.guard,hz]
  have hnv (z) (hz : z ∉ covered Z τ) : v.k z = 0 := by
    simp [v,Test.guard,hz]
  have hac : law P Z T ≪ P := withDensity_absolutelyContinuous _ _
  have heq : ∀ᵐ ω ∂law P Z T, ∀ p : Point, 0 < p.1 → p.1 < T →
      v.k (ω,p) = w.k (ω,p) := by
    filter_upwards [hex,positive hm hn hc h0 T,hc.filter_mono hac.ae_le] with ω hx hl hcad p hp hT
    obtain ⟨r,hr,hr'⟩ := hl
    obtain ⟨n,h⟩ := hx p.1 hT
    have hpos := hr.trans_le (hr' p.1 hT.le).2
    apply hyv
    refine ⟨?_,n,hp,h⟩
    rw [leftWeight, upperLeft_eq hcad hp, ENNReal.toReal_ofReal hpos.le]
    exact hpos
  have hzero (t : ℝ≥0) := D.N_null_of_intensity_null
    (measurableSet_eq_fun measurable_fst measurable_const) (time_fibre_null a t)
  have hv : MarkedPredictable F (fun z => b z * v.k z) := Measurable.mul hb v.pred
  refine Eq.trans ?_ ((field_atoms D v hm hn hc (T := T)).trans
    (Eq.trans ?_ ((project_left a hm hn h0 hc hv T).symm.trans ?_)))
  · apply lintegral_congr_ae
    filter_upwards [heq,(hzero 0).filter_mono hac.ae_le,(hzero T).filter_mono hac.ae_le]
      with ω hw h₁ h₂
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (before_meas T),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₁),
      ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.mp h₂)] with p hp h h'
    exact congrArg ENNReal.ofReal (hw p (pos_of_ne_zero h)
      (lt_of_le_of_ne (show p.1 ≤ T from hp) h')).symm
  · rw [← campbell_before D (leftWeight_pred ha) hv T]
    apply lintegral_congr_ae
    filter_upwards [hj,hc,unit_singletons D] with ω hj' hcad hu
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (before_meas T),ae_restrict_of_ae hu] with p hp hsing
    by_cases hz : (ω,p) ∈ covered Z τ
    · obtain ⟨hleft,n,hp0,htn⟩ := hz
      have hlim : 0 < Function.leftLim (fun t => Z t ω) p.1 := by
        by_contra! hneg
        rw [leftWeight,upperLeft_eq hcad hp0,ENNReal.ofReal_eq_zero.mpr hneg,
          ENNReal.toReal_zero] at hleft
        exact (lt_irrefl _) hleft
      rw [hj' p (hsing.trans_ne one_ne_zero) hp0 hp ⟨n,htn⟩ hlim,
        leftWeight,upperLeft_eq hcad hp0,ENNReal.toReal_ofReal hlim.le,
        ENNReal.ofReal_mul hlim.le,mul_assoc]
      rcases v.binary (ω,p) with h|h <;> simp [h]
    · simp [hnv _ hz]
  · apply lintegral_congr_ae
    filter_upwards [heq] with ω hw
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (before_meas T),
      ae_restrict_of_ae (no_fixed_time a 0),ae_restrict_of_ae (no_fixed_time a T)]
      with p hp h h'
    rw [hw p (pos_of_ne_zero h) (lt_of_le_of_ne (show p.1 ≤ T from hp) h')]

/-- Original general biased Poisson compensator with all nonnegative
predictable tests, with no boundedness of the multiplier or extra moment. -/
theorem biased_poisson_compensator {R : Ω → ℝ≥0 → ℝ → ℝ}
    (hm : Martingale Z F P) (hn : ∀ᵐ ω ∂P, ∀ t, 0 ≤ Z t ω)
    (h0 : ∀ᵐ ω ∂P, Z 0 ω = 1) (hc : ∀ᵐ ω ∂P, IsCadlag (fun t => Z t ω))
    (hR : Measurable[F.predictable.prod (borel ℝ)]
      (fun x : (ℝ≥0 × Ω) × ℝ => R x.1.2 x.1.1 x.2))
    (_hR0 : ∀ ω t y, 0 ≤ R ω t y)
    (ht : ∀ n, IsStoppingTime F (fun ω => (τ n ω : WithTop ℝ≥0)))
    (hex : ∀ᵐ ω ∂law P Z T, ∀ t < T, ∃ n, t ≤ τ n ω)
    (hj : ∀ n, ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      p.1 ≤ τ n ω → 0 < Function.leftLim (fun t => Z t ω) p.1 →
      Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 * (1 + p.2.2 * R ω p.1 p.2.1)) :
    let Q := law P Z T
    IsProbabilityMeasure Q ∧ ∀ f : ((ℝ≥0 × Ω) × ℝ × ℝ) → ℝ≥0∞,
      Measurable[F.predictable.prod inferInstance] f →
      AEMeasurable (fun ω => ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω) Q ∧
      (∫⁻ ω, ∫⁻ p in before T, f (rearrange (ω,p)) ∂D.N ω ∂Q) =
        ∫⁻ z, ENNReal.ofReal (1 + z.2.2.2 * R z.1 z.2.1 z.2.2.1) * f (rearrange z)
          ∂Q.prod ((intensity a).restrict (before T)) := by
  intro Q
  let b := fun z : Ω × Point => 1 + z.2.2.2 * R z.1 z.2.1 z.2.2.1
  have hb : MarkedPredictable F b := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have h := hR.comp (measurable_fst.prodMk (measurable_snd.fst :
      Measurable (fun z : (ℝ≥0 × Ω) × ℝ × ℝ => z.2.1)))
    exact measurable_const.add (measurable_snd.snd.mul h)
  have hac : Q ≪ P := withDensity_absolutelyContinuous _ _
  refine ⟨probability hm hn h0 T, fun f hf => bias_lift D hac hb T ?_ hf⟩
  intro k hk h01
  refine full_compensation D hac hb T ?_ hk h01
  intro w
  refine covered_test D hm hn h0 hc ht hex ?_ hb w
  filter_upwards [ae_all_iff.mpr hj] with ω hw p hp hp0 hT he hleft
  obtain ⟨n,h⟩ := he
  exact hw n p hp hp0 hT h hleft

#check @biased_poisson_compensator
#print axioms covered_test
#print axioms biased_poisson_compensator
end DotBias6
