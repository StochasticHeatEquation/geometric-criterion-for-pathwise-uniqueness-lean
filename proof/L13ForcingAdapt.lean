import L13Switch
import L13ImpulseTestOrder
import L13FiniteRank
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 270000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}


variable {B : Integral P F T}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}

open Unified.Physical27
open OrderChain.Analytic (domProof op)
open OrderChain.Terminal
open OrderChain.Rank (H)
open OrderChain.Spread (forcing forcing_mem forcing_meas forcing_order)
open scoped AnyRank.Stability
variable {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
   {n' : ℕ} {J : Inserts F n'} {b' v' : ScalarField Ω} {L' : ℝ}
   {M : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

lemma forcing_real (hδ : ValidDomain δ) (I : Inserts F n) (ω : Ω) (k : ℕ) (r : ℝ) :
    forcing hδ I ω k r = forcing hδ I ω k (r.toNNReal : ℝ) := by
  by_cases hr : 0 ≤ r
  · rw [Real.coe_toNNReal _ hr]
  have hh := Real.toNNReal_of_nonpos (le_of_not_ge hr)
  have h₀ i : ¬ I.time i ω < (0:Impulse.Time) := not_lt_of_ge bot_le
  simp only [forcing,Spread.injection,hh,NNReal.coe_zero,Real.toNNReal_zero,
    WithTop.coe_zero,h₀,if_false]


lemma forcing_rows (hδ : ValidDomain δ) (I : Inserts F n) (k : ℕ) (ω : Ω) (r : ℝ) :
    ⇑(forcing hδ I ω k r) =ᵐ[volume] Spread.process hδ I k r.toNNReal ω := by
  conv_lhs => rw [forcing_real hδ I ω k r]
  exact Spread.forcing_ae hδ I ω k _

lemma joint_of_pred (hv : PredictableField F v) :
    Measurable (Function.uncurry (fun p : Ω × ℝ => v p.2.toNNReal p.1)) := by
  have hm : Measurable (fun q : (Ω × ℝ) × ℝ => (q.1.1,q.1.2,q.2)) := by fun_prop
  exact (Tail.Pred.meas (H:=v) hv).comp hm

lemma adapted_of_pred (hv : PredictableField F v) (r : ℝ) :
    @Measurable (Ω × ℝ) ℝ ((F r.toNNReal).prod inferInstance) _
      (Function.uncurry (fun ω => v r.toNNReal ω)) := by
  have hp := AnyRank.Delayed.past hv r
  letI : MeasurableSpace Ω := F r.toNNReal
  have hm : Measurable (fun p : Ω × ℝ => (p,r)) := by fun_prop
  have hi := hp.comp hm
  simpa only [Function.comp_def,min_self,Function.uncurry_def] using hi

lemma forcing_joint (hδ : ValidDomain δ) (I : Inserts F n) (k : ℕ) :
    Measurable (Function.uncurry (fun ω => forcing hδ I ω k)) :=
  Spatial.from_rows (joint_of_pred (Spread.predictable hδ I k))
    (fun p => forcing_rows hδ I k p.1 p.2)

lemma forcing_adapted (hδ : ValidDomain δ) (I : Inserts F n) (k : ℕ) (r : ℝ) :
    Measurable[F r.toNNReal] (fun ω => forcing hδ I ω k r) :=
  @Spatial.from_rows Ω (F r.toNNReal) (fun ω => forcing hδ I ω k r)
    (fun ω => Spread.process hδ I k r.toNNReal ω)
    (adapted_of_pred (Spread.predictable hδ I k) r) (fun ω => forcing_rows hδ I k ω r)

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.forcing_joint
#print axioms OrderChain.StabilityB.forcing_adapted
