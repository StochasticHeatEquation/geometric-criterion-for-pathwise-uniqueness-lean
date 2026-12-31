import L13Modulate
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

def discrepancy (hδ : ValidDomain δ) (I : Inserts F n) (k : ℕ) :=
  smooth hδ I k - base hδ I

lemma discrepancy_mem (P : Measure Ω) (T : ℝ≥0) (hδ : ValidDomain δ)
    (I : Inserts F n) (k : ℕ) :
    Group16Stop.FieldL2 P F T (discrepancy hδ I k) :=
  (smooth_mem hδ T I P k).sub (base_mem hδ T I P)

def integrandCost (η : ℝ) (v : ScalarField Ω) (p : Ω × Plane) :=
  ‖scaled η v p‖ₑ ^ 2

lemma cost_pred (hv : PredictableField F v) (η : ℝ) :
    Measurable (integrandCost η v) := by
  have hm : Measurable (scaled η v) :=
    ((wm _).comp measurable_snd).mul (Tail.Pred.meas (H:=v) hv)
  exact hm.eNorm.pow_const (2:ℕ)

lemma energy_prod (hv : PredictableField F v) (P : Measure Ω) (T : ℝ≥0) (η : ℝ) :
    energy P T η v = ∫⁻ p, integrandCost η v p ∂P.prod (Clock.spaceTime T) := by
  have : SFinite (Clock.spaceTime T) := by unfold Clock.spaceTime; infer_instance
  exact (lintegral_prod _ (cost_pred hv η).aemeasurable).symm

lemma cost_dom (σ : Ω → ℝ≥0) (η : ℝ) (hδ : ValidDomain δ) (I : Inserts F n) (k : ℕ)
    (p : Ω × Plane) :
    integrandCost η (diffAt σ (discrepancy hδ I k) 0) p ≤
      integrandCost η (diffAt σ (base hδ I) 0) p := by
  have hs := spread_bound hδ k I p.1 (p.2.1.toNNReal,p.2.2)
  simp only [integrandCost,scaled,slice,diffAt,Pi.sub_apply,Pi.zero_apply,sub_zero,
    discrepancy,smooth,base]
  split
  · apply pow_le_pow_left₀ zero_le
    rw [← ofReal_norm,← ofReal_norm,norm_mul,norm_mul]
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (by
      rw [Real.norm_of_nonpos (sub_nonpos.mpr hs.2),Real.norm_of_nonneg (hs.1.trans hs.2)]
      linarith [hs.1]) (norm_nonneg _)
  exact le_rfl

lemma cost_vanish (σ : Ω → ℝ≥0) (η : ℝ) (hδ : ValidDomain δ) (I : Inserts F n)
    (p : Ω × Plane) :
    Tendsto (fun k => integrandCost η (diffAt σ (discrepancy hδ I k) 0) p) atTop (𝓝 0) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [spread_exact hδ I p.1 (p.2.1.toNNReal,p.2.2)] with k hk
  simp only [integrandCost,scaled,slice,diffAt,discrepancy,Pi.sub_apply,Pi.zero_apply,
    smooth,base,hk,sub_self,ite_self,mul_zero,eNorm_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]

theorem discrepancy_limit (P : Measure Ω) [IsProbabilityMeasure P] [F.IsComplete P] (T : ℝ≥0)
    (hδ : ValidDomain δ) (I : Inserts F n) (hη : 0 < η) (j : ℕ) :
    let ρ := layer T (base hδ I) j
    Tendsto (fun k => energy P T η (diffAt ρ (discrepancy hδ I k) 0)) atTop (𝓝 0) := by
  intro ρ
  have hs := Terminal.layer_stop (base_mem hδ T I P) j
  have hu := ((base_mem hδ T I P).stopped (zero_field P F T) hs).pred
  have hv k := ((discrepancy_mem P T hδ I k).stopped (zero_field P F T) hs).pred
  have hf := cut_bound (P:=P) (T:=T) (fun _ => T) j hu hη
  change energy P T η (diffAt (layer T (base hδ I) j) (base hδ I) 0) ≠ ∞ at hf
  rw [energy_prod hu] at hf
  unfold ρ
  simp_rw [fun k => energy_prod (hv k) P T η]
  have h := tendsto_lintegral_of_dominated_convergence
    (f:=fun _ => 0) _ (fun k => cost_pred (hv k) η)
    (fun k => Eventually.of_forall (cost_dom ρ η hδ I k)) hf
    (Eventually.of_forall (cost_vanish ρ η hδ I))
  simpa only [lintegral_zero] using h

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.discrepancy_limit
