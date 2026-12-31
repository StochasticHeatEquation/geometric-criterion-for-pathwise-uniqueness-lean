import K3TestIntegrable
import K3Realize
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local19 Unified.Local19.AbsorptionSign Unified.Stable
open scoped NNReal ENNReal
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω}
    {F : Filtration ℝ≥0 m} {a : Index} {γ : ℝ} {μ : FiniteMeasure ℝ} {f : AbsorptionSign.Test}
    {X : Paths.Process Ω} {u : Paths.Field Ω}


open Unified.Gaussian Unified.Theory10 Group13.Band
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {D : MarkedPRM a P F}

def coefficientAt (γ : ℝ) (u : Paths.Field Ω) (φ : ℝ → ℝ) (w : Ω) (q : ℝ≥0 × ℝ) :=
  φ q.2 * (u q.1 w q.2 : ℝ)^γ

theorem test_weight (sol : LocalSolution D γ μ X u)
    (b d : ℝ≥0) (sf : HasCompactSupport (⇑f)) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    ∀ᵐ w ∂P, Integrable (fun q => (f q.2 / (d:ℝ)) • coefficientAt γ u φ w q) (base b d) := by
  have hγ : 0 < γ := lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans a.property.1)) sol.admissible.1
  filter_upwards [raw_integrable (a:=a) sol.paths b d] with w hw
  have mu : Measurable (fun p : ℝ≥0 × ℝ => (u p.1 w p.2 : ℝ)) := by
    have h := (SHEClosed.Weighted.field_measurable F sol.paths.predictable).comp
      (show Measurable (fun p : ℝ≥0 × ℝ => (w,((p.1:ℝ),p.2))) by fun_prop)
    simpa [Function.comp_def,Function.uncurry,SHEClosed.Weighted.field] using NNReal.continuous_coe.measurable.comp h
  have hs := source_test b d ⟨hγ,sol.admissible.2⟩ sf mu (fun _ => NNReal.coe_nonneg _) hw
  obtain ⟨C,hC⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have h := hs.bdd_mul (hφ.1.continuous.measurable.comp measurable_snd).aestronglyMeasurable
    (ae_of_all _ fun p => hC p.2)
  apply (h.div_const (d:ℝ)).congr
  filter_upwards with p
  simp only [coefficientAt,smul_eq_mul,Function.comp_apply]
  ring

theorem tested (sol : LocalSolution D γ μ X u) (b d : ℝ≥0) (hd : 0 < d)
    (sf : HasCompactSupport (⇑f)) (nf : ∀ y, 0 ≤ f y) {φ : ℝ → ℝ} (hφ : IsTest φ) :
    let B := remove a b d hd f.continuous sf nf
    let Q := P[|absent D B]
    letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
    letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
    ∃ J, (complete_driver D B).Integral (fun z => markField γ u φ z.1 z.2) J ∧
      ∀ᵐ w ∂Q, ∀ t : ℝ≥0, pair (X t w) φ = pair μ φ +
        (1/2 : ℝ) * (∫ s in Ioc (0:ℝ) (t:ℝ), drift X φ w s) + J t w -
        ∫ q in {p : ℝ≥0 × ℝ | p.1 ≤ t}, (f q.2 / (d:ℝ)) • coefficientAt γ u φ w q ∂base b d := by
  intro B Q
  letI : IsProbabilityMeasure Q := cond_isProbabilityMeasure (absent_pos D B).ne'
  letI : IsProbabilityMeasure (completedLaw Q) := ⟨show Q univ = 1 from measure_univ⟩
  obtain ⟨_,I,hI,he⟩ := sol.equation φ hφ
  let H := coefficientAt γ u φ
  let g := fun z : Ω × Point => markField γ u φ z.1 z.2
  have mg : Measurable g := hI.predictable.measurable
  have mh (w) : Measurable (H w) := by
    have h := (markField_measurable sol.paths.predictable γ hφ.1.continuous.measurable w).comp
      (show Measurable (fun p : ℝ≥0 × ℝ => (p.1,p.2,(1:ℝ))) by fun_prop)
    unfold H coefficientAt
    simpa [Function.comp_def,markField] using h
  have ev (w) : (fun p => g (w,p)) =ᵐ[(intensity a).restrict B.carrier]
      fun p => p.2.2 • H w (p.1,p.2.1) := by
    filter_upwards [ae_restrict_mem B.measurable] with p hp
    have h : 1 < invHeight a d (f p.2.1) * p.2.2 := hp.2
    have nn : 0 ≤ invHeight a d (f p.2.1) := by
      have := sub_pos.mpr a.property.1
      have := coefficient_pos a
      have := nf p.2.1
      unfold invHeight
      positivity
    have z : 0 ≤ p.2.2 := le_of_not_gt fun hz =>
      (zero_lt_one.trans h).not_ge (mul_nonpos_of_nonneg_of_nonpos nn hz.le)
    simp [g,markField,H,coefficientAt,max_eq_left z,mul_comm]
  have ih := test_weight sol b d sf hφ
  have ig : ∀ᵐ w ∂P, IntegrableOn (fun p => g (w,p)) B.carrier (intensity a) := by
    filter_upwards [ih] with w hw
    exact (band_compensator a b d hd f.continuous sf nf _ (mh w) hw).1.integrable.congr (ev w).symm
  refine ⟨_,realize D B mg ig hI.isIntegral,?_⟩
  have hq : Q ≪ P := cond_absolutelyContinuous
  filter_upwards [hq.ae_le ih,hq.ae_le he] with w hw h t
  have eq := debt_time a b d hd f.continuous sf nf _ (mh w) hw t
  have e : debt B (fun p => g (w,p)) t = debt B (fun p => p.2.2 • H w (p.1,p.2.1)) t :=
    integral_congr_ae (ae_restrict_of_ae (ev w))
  rw [(h t).2.2.2,e,eq]
  ring
#print axioms test_weight
#print axioms tested
end SHEUnified.K3.Cut