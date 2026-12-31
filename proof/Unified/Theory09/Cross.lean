import Unified.Theory09.Residual

open MeasureTheory Filter Set SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {W : WhiteNoise P F}
    {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ}
    {a γ : ℝ} {f g : ℝ → ℝ} {σ : Ω → WithTop ℝ≥0}

theorem stopped_as_restrict (hσ : IsStoppingTime F σ) :
    stopped P σ = (P.prod volume).restrict
      {p : Ω × ℝ | 0 < p.2 ∧ (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1} := by
  have he : P.prod (volume.restrict (Ioi (0:ℝ))) =
      (P.prod volume).restrict (univ ×ˢ Ioi (0:ℝ)) := by
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [stopped,he,Measure.restrict_restrict (cut_measurable hσ),inter_comm]
  congr 1
  ext p
  simp

theorem walsh_order (P : Measure Ω) [IsProbabilityMeasure P] (G : ℝ × Ω × ℝ → ℝ) :
    (∫ p, G p ∂volume.prod (P.prod volume)) =
      ∫ p : (Ω × ℝ) × ℝ, G (p.1.2,p.1.1,p.2) ∂(P.prod volume).prod volume := by
  let e := (MeasurableEquiv.prodComm : Ω × ℝ ≃ᵐ ℝ × Ω).prodCongr (MeasurableEquiv.refl ℝ)
  have he : MeasurePreserving e ((P.prod volume).prod volume) ((volume.prod P).prod volume) :=
    Measure.measurePreserving_swap.prod (MeasurePreserving.id _)
  exact ((measurePreserving_prodAssoc volume P volume).integral_comp' G).symm.trans
    (he.integral_comp' (fun p => G (p.1.1,p.1.2,p.2))).symm

/-- The Gaussian mixed second variation for physical tests. The factor 2
comes from the two √2 factors in the weak equation. -/
theorem physical_cross [F.IsRightContinuous] [F.IsComplete P]
    (S : Gaussian.Solution W γ μ X u) (ha : 0 < a) (n : ℕ) (T t : ℝ≥0)
    (hf : Gaussian.IsTest f) (hg : Gaussian.IsTest g) :
    let σ := shapeStop X u a (2*γ) n T t
    (∫ ω, stoppedProcess (residual μ X f) σ t ω * stoppedProcess (residual μ X g) σ t ω ∂P) =
      2 * ∫ p, f p.2 * g p.2 * rate u (2*γ) p ∂(stopped P σ).prod volume := by
  intro σ
  have hσ : IsStoppingTime F σ := shapeStop_time S.paths ha _ n T t
  refine (test_cross S ha n T t hf hg).trans ?_
  change 2 * (∫ p, zeroExtendField (timeWindow 0 t (stopField σ (testField u γ f))) p *
    zeroExtendField (timeWindow 0 t (stopField σ (testField u γ g))) p ∂volume.prod (P.prod volume)) = _
  rw [walsh_order,stopped_as_restrict hσ,Measure.restrict_prod_eq_prod_univ]
  have hm : MeasurableSet {p : Ω × ℝ | 0 < p.2 ∧ (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1} :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter (cut_measurable hσ)
  rw [← integral_indicator (hm.prod MeasurableSet.univ)]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  by_cases hs : 0 < p.1.2
  · have hs' := Real.toNNReal_pos.mpr hs
    by_cases hle : (p.1.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1.1
    · have ht := WithTop.coe_le_coe.mp (hle.trans (show σ p.1.1 ≤ t from min_le_left ..))
      have he : p.1.2.toNNReal ∈ Ioc (0:ℝ≥0) t := ⟨hs',ht⟩
      simp only [zeroExtendField,ite_eq_left hs.le,timeWindow,ite_eq_left he,stopField,
        ite_eq_left (And.intro hs' hle),testField,Gaussian.integrand,rate,leftField,
        indicator_of_mem (show p ∈ {q : Ω × ℝ | 0 < q.2 ∧
          (q.2.toNNReal : WithTop ℝ≥0) ≤ σ q.1} ×ˢ (univ : Set ℝ) from ⟨⟨hs,hle⟩,trivial⟩)]
      rw [mul_mul_mul_comm,← sq,← Real.rpow_two,← Real.rpow_mul (NNReal.coe_nonneg _),mul_comm γ]
    · simp only [zeroExtendField,timeWindow,stopField,hle,and_false,ite_false,ite_self,mul_zero,
        indicator_of_notMem (show p ∉ {q : Ω × ℝ | 0 < q.2 ∧
          (q.2.toNNReal : WithTop ℝ≥0) ≤ σ q.1} ×ˢ (univ : Set ℝ) from fun hp => hle hp.1.2)]
  · have hs' := mt Real.toNNReal_pos.mp hs
    simp [zeroExtendField,timeWindow,hs,hs',indicator]

end Unified.Theory09
