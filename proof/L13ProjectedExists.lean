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
set_option maxHeartbeats 1200000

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

variable {W : WhiteNoise P F}

def input (A : Heat) (D : Set ℝ) (T : ℝ≥0) (μ : Start Ω) (R : Source Ω)
    (ω : Ω) (p : Plane) := initial A T D (μ ω) p + source A T D (R ω) p

theorem mild_iff :
    Group16Stop.Mild P F T D A μ R 0 v (B.vector (drive A T b v) T) ↔
    Driven B D A b v (input A D T μ R) := by
  simp only [Group16Stop.Mild,Driven,no_drift,input]

theorem projected_exists (hb : Multiplier F D b L)
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v))
    (a : Smooth.Frame) :
    ∃ u, Group16Stop.Mild P F T D A μ R 0 u
      ((SpatialInput.integral a W T).vector (drive A T b u) T) := by
  have h : Driven (WalshLine.integral W T) D A b v (input A D T μ R) :=
    mild_iff.mp (original_mild hb hv)
  obtain ⟨u,hu⟩ := h.replace (WalshLine.spec W T).adapt (SpatialInput.spec a W T).adapt hb
  exact ⟨u,mild_iff.mpr hu⟩

theorem all_projected (hb : Multiplier F D b L)
    (hv : Group16Stop.Mild P F T D A μ R 0 v (Group16Stop.white W A T b v)) :
    ∃ U, Observations.Projected W T D A μ R b U := by
  choose U hU using fun i => projected_exists hb hv (Smooth.frame i)
  exact ⟨U,hU⟩

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.projected_exists
#print axioms OrderChain.StabilityB.all_projected
