import L13Discrepancy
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


variable {B : Integral P F T}

/-- A target equation and the ordinary density equations on the same
    driver. The common part d of the input need not have any moments. -/
structure Family (B : Integral P F T) (D : Set ℝ) (A : Heat) (b : ScalarField Ω)
    (d : Ω → Plane → ℝ) (hδ : ValidDomain δ) (I : Inserts F n)
    (v : ScalarField Ω) (U : ℕ → ScalarField Ω) : Prop where
  actual : Driven B D A b v (fun ω p => d ω p + raw hδ I ω p)
  approximants : ∀ k, Driven B D A b (U k) (fun ω p => d ω p + spread hδ k I ω p)

lemma Family.change (a : Family B D A b d hδ I v U) (k : ℕ) :
    Change P T D (fun ω p => d ω p + spread hδ k I ω p)
      (fun ω p => d ω p + raw hδ I ω p) (discrepancy hδ I k) := by
  filter_upwards with ω
  filter_upwards [(Spread.at_positive (u:=spread hδ k I ω) T).filter_mono (ae_mono (strip_le T D)),
    (Spread.at_positive (u:=raw hδ I ω) T).filter_mono (ae_mono (strip_le T D))] with p hh he
  simp only [slice,discrepancy,Pi.sub_apply,smooth,base,hh,he,add_sub_add_left_eq_sub]

theorem Family.energy_limit (a : Family B D A b d hδ I v U)
    (ha : ScalarAdapted B) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hη : 0 < η) (hr : noiseRate B.a L η ≤ 1/2) (j : ℕ) :
    let ρ := layer T (base hδ I) j
    Tendsto (fun k => energy P T η (onD D (diffAt ρ (U k) v))) atTop (𝓝 0) := by
  intro ρ
  have hρ := Terminal.layer_stop (base_mem hδ T I P) j
  have ht : ∀ᵐ ω ∂P, ρ ω ≤ T := ae_of_all _ fun ω => cut_le _ _ _ _
  have hz := ENNReal.Tendsto.const_mul (a:=4)
    (discrepancy_limit P T hδ I hη j) (Or.inr (by norm_num))
  rw [mul_zero] at hz
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz
    (fun _ => zero_le) ?_
  intro k
  exact single_estimate B ha hD hb hρ ht (a.approximants k) a.actual
    (a.change k) (discrepancy_mem P T hδ I k) hη hr

theorem Family.in_measure (a : Family B D A b d hδ I v U)
    (ha : ScalarAdapted B) (hD : MeasurableSet D) (hb : Multiplier F D b L)
    (hη : 0 < η) (hr : noiseRate B.a L η ≤ 1/2) (j : ℕ) :
    let ρ := layer T (base hδ I) j
    TendstoInMeasure (P.prod (Clock.spaceTime T))
      (fun k => scaled η (onD D (diffAt ρ (U k) v))) atTop 0 := by
  intro ρ
  apply scaled_limit (F:=F)
  · intro k
    exact domain_pred hD (((a.approximants k).1).stopped a.actual.1
      (Terminal.layer_stop (base_mem hδ T I P) j)).pred
  exact a.energy_limit ha hD hb hη hr j

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Family.energy_limit
#print axioms OrderChain.StabilityB.Family.in_measure
