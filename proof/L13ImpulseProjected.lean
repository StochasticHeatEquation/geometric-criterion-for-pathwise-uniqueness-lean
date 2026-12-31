import L13ImpulseFull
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

theorem projected_impulse_order (B : Integral P F T) (hB : ProjectedWhite B W Q)
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = b' s ω z)
    (hc : DensityComparison B hδ hδ' b b')
    (hx : StartData P F T hδ x d) (hx' : StartData P F T hδ' x' d')
    (ho : ∀ᵐ ω ∂P, 0 ≤ x ω ∧ x ω ≤ x' ω)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hs' : ∀ t, t ≤ T → SupportedAt P δ' J t) (hi : OrderedImpulses P T I J)
    (hv : Driven B (spatialDomain δ) (stableHeat δ) b v (fun ω p => d ω p + raw hδ I ω p))
    (hv' : Driven B (spatialDomain δ') (stableHeat δ') b' v' (fun ω p => d' ω p + raw hδ' J ω p)) :
    Fields P T δ δ' v v' ∧ Tests P T
      (fun t {_f} h₂ => ImpulseRead B hδ x I b v t h₂)
      (fun t {_f} h₂ => ImpulseRead B hδ' x' J b' v' t h₂) :=
  linear_impulse_smoothing B hB.adapt hδ hδ' hsub hb hb' hsame hc hx hx' ho hs hs' hi hv hv'

def DensityPositive (B : Integral P F T) (hδ : ValidDomain δ) (b : ScalarField Ω) : Prop :=
  ∀ (x : Ω → H) (d : Ω → Plane → ℝ) (g : Ω → ℝ → H) (y : Ω → Plane → ℝ) (u : ScalarField Ω),
    StartData P F T hδ x d → DensityData P F T hδ g y →
    (∀ᵐ ω ∂P, 0 ≤ x ω) →
    (∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r) →
    Driven B (spatialDomain δ) (stableHeat δ) b u (fun ω p => d ω p + y ω p) →
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice (onD (spatialDomain δ) u) ω p) ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ h₂ : MemLp f 2 volume, ∀ᵐ ω ∂P, 0 ≤ DensityRead B hδ x g b u t h₂ ω

theorem projected_impulse_positive (B : Integral P F T) (hB : ProjectedWhite B W Q)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hc : DensityPositive B hδ b) (hx : StartData P F T hδ x d)
    (ho : ∀ᵐ ω ∂P, 0 ≤ x ω) (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hv : Driven B (spatialDomain δ) (stableHeat δ) b v (fun ω p => d ω p + raw hδ I ω p)) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice (onD (spatialDomain δ) v) ω p) ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ h₂ : MemLp f 2 volume, ∀ᵐ ω ∂P, 0 ≤ ImpulseRead B hδ x I b v t h₂ ω := by
  have ha := hB.adapt
  obtain ⟨U,hU⟩ := hv.approximate ha hb
  have hi : OrderedImpulses P T I I := ae_of_all _ fun _ _ _ _ => le_rfl
  have h k := hc x d _ _ (U k) hx (density_data P T hδ I k) ho
    ((forcing_order hδ hδ (Subset.refl _) hi k).mono fun _ hw => hw.mono fun _ h => h.1)
    (hU.approximants k)
  have hm := spatialDomain_meas δ
  refine ⟨(hU.space_time hU ha hm hm hb hb (fun k =>
    ((h k).1.mono fun _ hw => hw.mono fun _ hp => ⟨hp,le_rfl⟩))).mono
      (fun _ hw => hw.mono fun _ hp => hp.1),?_⟩
  intro t ht f M hf hM hp h₂
  exact (hU.test_order hU ha (domProof δ hδ) (domProof δ hδ) hm hm hb hb hi (hs t ht) (hs t ht)
    hf hM hp h₂ ht (q:=StartRead hδ x t h₂) (q':=StartRead hδ x t h₂)
    (fun k => ((h k).2 t ht f M hf hM hp h₂).mono fun _ h => ⟨h,le_rfl⟩)).mono fun _ h => h.1

end OrderChain.StabilityB
#check OrderChain.StabilityB.projected_impulse_order
#check OrderChain.StabilityB.projected_impulse_positive
#print axioms OrderChain.StabilityB.projected_impulse_order
#print axioms OrderChain.StabilityB.projected_impulse_positive
