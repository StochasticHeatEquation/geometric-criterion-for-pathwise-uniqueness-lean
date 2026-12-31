import DotBias6.QCamp
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}


theorem mean_raw {N : Ω → Measure Point}
    (hp : AEMeasurable (fun ω => ∫⁻ p, ENNReal.ofReal (g (ω,p)) ∂N ω) Q)
    (hn : AEMeasurable (fun ω => ∫⁻ p, ENNReal.ofReal (-g (ω,p)) ∂N ω) Q)
    (hi : ∀ᵐ ω ∂Q, Integrable (fun p => g (ω,p)) (N ω))
    (hb : (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |g (ω,p)| ∂N ω ∂Q) ≠ ∞) :
    Integrable (fun ω => ∫ p, g (ω,p) ∂N ω) Q ∧
    (∫ ω, ∫ p, g (ω,p) ∂N ω ∂Q) =
      (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (g (ω,p)) ∂N ω ∂Q).toReal -
      (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (-g (ω,p)) ∂N ω ∂Q).toReal := by
  have hp' : (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (g (ω,p)) ∂N ω ∂Q) ≠ ∞ :=
    ne_top_of_le_ne_top hb (lintegral_mono fun ω => lintegral_mono fun p =>
      ENNReal.ofReal_le_ofReal (le_abs_self _))
  have hn' : (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (-g (ω,p)) ∂N ω ∂Q) ≠ ∞ :=
    ne_top_of_le_ne_top hb (lintegral_mono fun ω => lintegral_mono fun p =>
      ENNReal.ofReal_le_ofReal (neg_le_abs _))
  have he : (fun ω => ∫ p, g (ω,p) ∂N ω) =ᵐ[Q] fun ω =>
      (∫⁻ p, ENNReal.ofReal (g (ω,p)) ∂N ω).toReal -
      (∫⁻ p, ENNReal.ofReal (-g (ω,p)) ∂N ω).toReal :=
    hi.mono fun ω hω => integral_eq_lintegral_pos_part_sub_lintegral_neg_part hω
  have h₁ := integrable_toReal_of_lintegral_ne_top hp hp'
  have h₂ := integrable_toReal_of_lintegral_ne_top hn hn'
  refine ⟨(h₁.sub h₂).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_sub h₁ h₂,
    integral_toReal hp (ae_lt_top' hp hp'),integral_toReal hn (ae_lt_top' hn hn')]

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem QCamp.meas (c : QCamp D Q R T) (hg : MarkedPredictable F g) :
    AEMeasurable (fun ω => ∫⁻ p, ENNReal.ofReal (g (ω,p)) ∂D.N ω) Q :=
  ((campbell D (Measurable.ennreal_ofReal hg)).1).mono_ac c.ac

theorem QCamp.pred_w (c : QCamp D Q R T) (hg : MarkedPredictable F g) :
    MarkedPredictable F (weighted R g) :=
  Measurable.mul (Measurable.add measurable_const c.pred) hg

theorem QCamp.abs_eq (c : QCamp D Q R T) (hg : MarkedPredictable F g)
    (hz : ∀ z, T < z.2.1 → g z = 0) :
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |g (ω,p)| ∂D.N ω ∂Q) =
      ∫⁻ ω, ∫⁻ p, ENNReal.ofReal |weighted R g (ω,p)| ∂intensity a ∂Q := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have h := c.test (g := fun z => |g z|) (Measurable.norm hg)
    (fun z ht => by simp [hz z ht])
  rw [h]
  apply lintegral_congr
  intro ω
  apply lintegral_congr
  intro p
  simp only [weighted,abs_mul,abs_of_nonneg (add_nonneg zero_le_one (c.nonneg (ω,p)))]

theorem QCamp.test_neg (c : QCamp D Q R T) (hg : MarkedPredictable F g)
    (hz : ∀ z, T < z.2.1 → g z = 0) :
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (-g (ω,p)) ∂D.N ω ∂Q) =
      ∫⁻ ω, ∫⁻ p, ENNReal.ofReal (-weighted R g (ω,p)) ∂intensity a ∂Q := by
  have hn : MarkedPredictable F (fun z => -g z) := Measurable.neg hg
  have he := c.test hn (fun z ht => by simp [hz z ht])
  simpa only [weighted,mul_neg] using he

theorem mean_mu (μ : Measure Point) [SFinite μ] (hm : Measurable g)
    (hi : ∀ᵐ ω ∂Q, Integrable (fun p => g (ω,p)) μ)
    (hb : (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |g (ω,p)| ∂μ ∂Q) ≠ ∞) :
    Integrable (fun ω => ∫ p, g (ω,p) ∂μ) Q ∧
    (∫ ω, ∫ p, g (ω,p) ∂μ ∂Q) =
      (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (g (ω,p)) ∂μ ∂Q).toReal -
      (∫⁻ ω, ∫⁻ p, ENNReal.ofReal (-g (ω,p)) ∂μ ∂Q).toReal :=
  mean_raw (g := g) (N := fun _ => μ) (Q := Q)
    (Measurable.lintegral_prod_right' (ν := μ) hm.ennreal_ofReal).aemeasurable
    (Measurable.lintegral_prod_right' (ν := μ) hm.neg.ennreal_ofReal).aemeasurable hi hb

theorem QCamp.signed (c : QCamp D Q R T) (hg : MarkedPredictable F g)
    (hz : ∀ z, T < z.2.1 → g z = 0)
    (hi : ∀ᵐ ω ∂Q, Integrable (fun p => g (ω,p)) (D.N ω))
    (hj : ∀ᵐ ω ∂Q, Integrable (fun p => weighted R g (ω,p)) (intensity a))
    (hb : (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |weighted R g (ω,p)| ∂intensity a ∂Q) ≠ ∞) :
    Integrable (fun ω => ∫ p, g (ω,p) ∂D.N ω) Q ∧
    Integrable (fun ω => ∫ p, weighted R g (ω,p) ∂intensity a) Q ∧
    (∫ ω, ∫ p, g (ω,p) ∂D.N ω ∂Q) =
      ∫ ω, ∫ p, weighted R g (ω,p) ∂intensity a ∂Q := by
  have hm := (c.pred_w hg).measurable
  have hn : MarkedPredictable F (fun z => -g z) := Measurable.neg hg
  have hh : (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |g (ω,p)| ∂D.N ω ∂Q) ≠ ∞ := 
    ne_of_eq_of_ne (c.abs_eq hg hz) hb
  have hpos := c.meas (g := g) hg
  have hneg : AEMeasurable (fun ω => ∫⁻ p, ENNReal.ofReal (-g (ω,p)) ∂D.N ω) Q :=
    c.meas (g := fun z => -g z) hn
  have e1 := mean_raw (g := g) (N := D.N) (Q := Q) hpos hneg hi hh
  have e2 := mean_mu (intensity a) hm hj hb
  exact ⟨e1.1,e2.1,e1.2.trans ((congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal)
    (c.test hg hz) (c.test_neg hg hz)).trans e2.2.symm)⟩

#print axioms QCamp.signed
end DotBias6
