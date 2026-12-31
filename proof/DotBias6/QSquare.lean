import DotBias6.QCross
import DotBias6.QCut
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem terminal_raw (M : Measure Point) {f : Point → ℝ} (h : ∀ p, v < p.1 → f p = 0) :
    (∫ p in before v, f p ∂M) = ∫ p, f p ∂M := by
  rw [← integral_indicator (before_meas v)]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ before v
  · exact indicator_of_mem hp _
  · rw [indicator_of_notMem hp,h p (lt_of_not_ge hp)]

theorem cen_square_path (c : QCamp D Q R T) (w : QWindow a F R v g) :
    ∀ᵐ ω ∂Q, (cen D R g v ω)^2 =
      (∫ p, (g (ω,p))^2 ∂D.N ω) + 2 * ((∫ p, crossTest D R g (ω,p) ∂D.N ω) -
        ∫ p, weighted R (crossTest D R g) (ω,p) ∂intensity a) := by
  filter_upwards [int_N c.ac D w.orig,c.ac.ae_le D.sigmaFinite_ae,c.ac.ae_le (marked_diagonal D)]
    with ω hi hσ hd
  letI := hσ
  rw [cen,terminal_raw _ (fun p ht => w.stop (ω,p) ht),
    terminal_raw _ (v := v) (f := fun p => weighted R g (ω,p))
      (fun p ht => by simp [weighted,w.stop (ω,p) ht])]
  refine (cross_diff hi (int_mu w.tilt ω) hd (no_diagonal a)).trans ?_
  refine congrArg (fun z : ℝ => (∫ p, g (ω,p)^2 ∂D.N ω) + 2*z) ?_
  exact congrArg₂ (· - ·)
    (integral_congr_ae (ae_of_all _ fun p => (cross_formula w hi p).1.symm))
    (integral_congr_ae (ae_of_all _ fun p => (cross_formula w hi p).2.symm))

theorem cen_square [F.IsComplete P] (c : QCamp D Q R T) (w : QWindow a F R v g)
    (hv : v ≤ T) (hg : ∀ z, |g z| ≤ 1) :
    Integrable (fun ω => (cen D R g v ω)^2) Q ∧
    ENNReal.ofReal (∫ ω, (cen D R g v ω)^2 ∂Q) =
      ∫⁻ ω, ∫⁻ p, ENNReal.ofReal ((1+tiltB R (ω,p)) * (g (ω,p))^2) ∂intensity a ∂Q := by
  letI := c.probability
  let f := fun z => (g z)^2
  have hp : MarkedPredictable F f := Measurable.pow_const w.orig.pred _
  have h := w.dom c hp (fun z => by
    rw [show f z = g z ^ 2 from rfl,abs_pow,sq]
    exact mul_le_of_le_one_right (abs_nonneg _) (hg z))
  obtain ⟨h₁,h₂,h₃⟩ := c.signed h.orig.pred (fun z ht => h.stop z (hv.trans_lt ht))
    (int_N c.ac D h.orig) (ae_of_all Q (int_mu h.tilt)) (totalAbs_fin h.tilt)
  obtain ⟨hu,hv',he⟩ := cross_mean c w hv
  have hi := (hu.sub hv').const_mul (2:ℝ)
  let U := fun ω => ∫ p, crossTest D R g (ω,p) ∂D.N ω
  let V := fun ω => ∫ p, weighted R (crossTest D R g) (ω,p) ∂intensity a
  have hh : (fun ω => cen D R g v ω ^ 2) =ᵐ[Q]
      (fun ω => (∫ p, f (ω,p) ∂D.N ω) + 2 * (U - V) ω) := cen_square_path c w
  refine ⟨(h₁.add hi).congr hh.symm,?_⟩
  have he' : (∫ ω, cen D R g v ω ^ 2 ∂Q) =
      ∫ ω, ∫ p, weighted R f (ω,p) ∂intensity a ∂Q := by
    rw [integral_congr_ae hh,integral_add h₁ hi]
    dsimp only [U,V,Pi.sub_apply]
    rw [integral_const_mul,integral_sub hu hv',he,sub_self,mul_zero,add_zero]
    exact h₃
  have hn (ω : Ω) (p : Point) : 0 ≤ weighted R f (ω,p) :=
    mul_nonneg (add_nonneg zero_le_one (c.nonneg _)) (sq_nonneg _)
  rw [he',ofReal_integral_eq_lintegral_ofReal h₂ (ae_of_all _ fun ω => integral_nonneg (hn ω))]
  apply lintegral_congr
  intro ω
  exact ofReal_integral_eq_lintegral_ofReal (int_mu h.tilt ω) (ae_of_all _ (hn ω))

#print axioms cen_square
#print axioms cen_square_path
end DotBias6
