import L13WhiteMixed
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
open Unified.LinearInputs16.Unique
open OrderChain.Terminal
open OrderChain.Rank (H)
open OrderChain.Spread (forcing forcing_mem forcing_meas forcing_order)
open scoped AnyRank.Stability
variable {δ' : Option (ℝ × ℝ)} {hδ' : ValidDomain δ'}
   {n' : ℕ} {J : Inserts F n'} {b' v' : ScalarField Ω} {L' : ℝ}
   {M : ℝ} {f : ℝ → ℝ} {t : ℝ≥0}

variable {x x' : Ω → H} {g g' : Ω → ℝ → H} {y y' : Ω → Plane → ℝ}

variable {W : WhiteNoise P F} {Q : Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}

open OrderChain.Analytic (mask)
open AnyRank.Caps (Density HasVersion source_version)

variable {Bₙ : ℕ → Integral P F T} {Qₙ : ℕ → Unified.LinearInputs16.Spatial →L[ℝ] Unified.LinearInputs16.Spatial}
    {K : Rows A}


def finiteRead (B : Integral P F T) (hδ : ValidDomain δ) (μ : Start Ω) (g : Ω → ℝ → H)
    (I : Inserts F n) (b v : ScalarField Ω) (t : ℝ≥0) (h₂ : MemLp f 2 volume) (ω : Ω) :=
  ordinary hδ g t h₂ ω + ((∫ z, stableTest δ t f (0,z) ∂(μ ω).toMeasure) + echo δ I ω t f) +
    B.scalar (testField (spatialDomain δ) (analyticRows δ hδ) f t b v) t ω

lemma finiteRead_eq (B : Integral P F T) (hδ : ValidDomain δ) (hμ : Measurable[F 0] μ)
    (g : Ω → ℝ → H) (I : Inserts F n) (b v : ScalarField Ω) (t : ℝ≥0) (h₂ : MemLp f 2 volume) :
    finiteRead B hδ μ g I b v t h₂ = mixed B hδ g (prepend μ hμ I) b v t h₂ := by
  funext ω
  rw [finiteRead,mixed,tested,prepend_echo]

/-- Conditional reduction. The finite-rank density comparison has to be
    supplied for actual projections of the given W. -/
theorem white_finite_start (W : WhiteNoise P F) {ν : Start Ω}
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hc : ∀ k, DensityComparison (SpatialInput.sequence W T k) hδ hδ' b b')
    (hg : DensityData P F T hδ g y) (hg' : DensityData P F T hδ' g' y')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ g' ω r)
    (hμ : Measurable[F 0] μ) (hν : Measurable[F 0] ν)
    (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hνD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(ν ω).toMeasure, z ∈ spatialDomain δ')
    (hstart : ∀ᵐ ω ∂P, (μ ω).toMeasure ≤ (ν ω).toMeasure)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hs' : ∀ t, t ≤ T → SupportedAt P δ' J t) (hi : OrderedImpulses P T I J)
    (hv : Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v (fun ω p => y ω p + (Spread.early hδ p ((0:ℝ≥0):Impulse.Time) (μ ω) + raw hδ I ω p)))
    (hv' : Driven (WalshLine.integral W T) (spatialDomain δ') (stableHeat δ') b' v' (fun ω p => y' ω p + (Spread.early hδ' p ((0:ℝ≥0):Impulse.Time) (ν ω) + raw hδ' J ω p))) :
    Fields P T δ δ' v v' ∧ Tests P T
      (fun t {_f} h₂ => finiteRead (WalshLine.integral W T) hδ μ g I b v t h₂)
      (fun t {_f} h₂ => finiteRead (WalshLine.integral W T) hδ' ν g' J b' v' t h₂) := by
  have hh := white_mixed_order W hδ hδ' hsub hb hb' hsame hc hg hg' ho
    (fun t ht => prepend_supported hμ hμD (hs t ht))
    (fun t ht => prepend_supported hν hνD (hs' t ht))
    (prepend_order hμ hν hstart hi) (v:=v) (v':=v')
    (by simpa only [prepend_raw] using hv) (by simpa only [prepend_raw] using hv')
  refine ⟨hh.1,?_⟩
  intro t ht f M hf hm hp h₂
  simp only [finiteRead_eq _ _ hμ,finiteRead_eq _ _ hν]
  exact hh.2 t ht f M hf hm hp h₂

end OrderChain.StabilityB
#check OrderChain.StabilityB.white_finite_start
#print axioms OrderChain.StabilityB.white_finite_start
