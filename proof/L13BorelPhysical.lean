import L13StripPair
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


open OrderChain.Borel (trunc trunc_meas trunc_le trunc_event trunc_mem row_limit)
open OrderChain.Spread (obs dual)
variable {s : ℝ≥0}

def physicalState (B : Integral P F T) (δ : Domain) (μ : Start Ω) (g : Ω → ℝ → H)
    (I : Inserts F n) (b v : ScalarField Ω) (t : ℝ≥0) (f : ℝ → ℝ) (ω : Ω) :=
  forcingState δ μ g I t f ω + B.scalar
    (fun s ω z => stableTest δ t f (s,z) * (b s ω z * v s ω z)) t ω

lemma physicalState_read (B : Integral P F T) (hδ : ValidDomain δ)
    (hb : Multiplier F (spatialDomain δ) b L)
    (μ : Start Ω) (g : Ω → ℝ → H) (I : Inserts F n) (t : ℝ≥0) (f : ℝ → ℝ) :
    physicalState B δ μ g I b v t f =
      reading B (spatialDomain δ) (analyticRows δ hδ) (forcingState δ μ g I t f) b v f t := by
  have he : testField (spatialDomain δ) (analyticRows δ hδ) f t b v =
      fun s ω z => stableTest δ t f (s,z) * (b s ω z * v s ω z) := by
    funext s ω z
    by_cases hz : z ∈ spatialDomain δ
    · rw [testField,analytic_propTest δ hδ f t s hz]
    rw [testField,hb.supp s ω z hz,zero_mul,mul_zero,mul_zero]
  funext ω
  rw [physicalState,reading,he]

lemma finiteRead_physical (B : Integral P F T) (hδ : ValidDomain δ)
    (μ : Start Ω) (I : Inserts F n) (v b : ScalarField Ω)
    (hg : DensityData P F T hδ g y) (ht : t ≤ T) (h₂ : MemLp f 2 volume) :
    finiteRead B hδ μ g I b v t h₂ =ᵐ[P]
      reading B (spatialDomain δ) (analyticRows δ hδ) (forcingState δ μ g I t f) b v f t := by
  filter_upwards [ordinary_state hδ hg ht h₂] with ω he
  rw [finiteRead,reading,forcingState,he]

/-- Only the finite-dimensional *ordinary density* comparison remains here.
    No assumption on the projected fields or convergence at a test is made. -/
theorem white_borel_of_density (W : WhiteNoise P F) {ν : Start Ω}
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
    Fields P T δ δ' v v' ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P,
        0 ≤ physicalState (WalshLine.integral W T) δ μ g I b v t f ω ∧
        physicalState (WalshLine.integral W T) δ μ g I b v t f ω ≤
        physicalState (WalshLine.integral W T) δ' ν g' J b' v' t f ω := by
  have H := white_finite_start W hδ hδ' hsub hb hb' hsame hc hg hg' ho
    hμ hν hμD hνD hstart hs hs' hi hv hv'
  refine ⟨H.1,?_⟩
  intro t ht f M hf hm hp
  rw [physicalState_read _ hδ hb,physicalState_read _ hδ' hb']
  refine all_bounded _ (WalshLine.spec W T).adapt (domProof δ hδ) (domProof δ' hδ')
    (spatialDomain_meas _) (spatialDomain_meas _) hb hb' hv.1 hv'.1 ht
    (forcingState_limit hδ μ I hg ht hf hm) (forcingState_limit hδ' ν J hg' ht hf hm)
    ?_ hf hm hp
  intro φ hf' hm' hp' h₂
  filter_upwards [H.2 t ht φ M hf' hm' hp' h₂,
    finiteRead_physical (WalshLine.integral W T) hδ μ I v b hg ht h₂,
    finiteRead_physical (WalshLine.integral W T) hδ' ν J v' b' hg' ht h₂] with ω hw hx hy
  rwa [← hx,← hy]

end OrderChain.StabilityB
#check OrderChain.StabilityB.white_borel_of_density
#print axioms OrderChain.StabilityB.white_borel_of_density
