import L13ForcingAdapt
import L13PulseMass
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

/-- A zero-extended L² start and a space-time representative of its heat orbit. -/
structure StartData (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0)
    (hδ : ValidDomain δ) (x : Ω → H) (d : Ω → Plane → ℝ) : Prop where
  known : Measurable[F 0] x
  supported : ∀ᵐ ω ∂P, Analytic.mask δ (x ω) = x ω
  representative : ∀ᵐ ω ∂P, AEStronglyMeasurable (d ω) (Clock.spaceTime T) ∧
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ⇑(op hδ 0 r.toNNReal (x ω)) =ᵐ[volume] fun z => d ω (r,z)

/-- Adapted density and a representative of its ordinary Duhamel integral.
    Only pathwise integrability is imposed. -/
structure DensityData (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0)
    (hδ : ValidDomain δ) (g : Ω → ℝ → H) (y : Ω → Plane → ℝ) : Prop where
  measurable : Measurable (Function.uncurry g)
  adapted : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), Measurable[F r.toNNReal] (fun ω => g ω r)
  supported : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), Analytic.mask δ (g ω r) = g ω r
  square : AnyRank.Caps.Density P T g
  version : AnyRank.Caps.HasVersion P F T g
  mass : ∀ᵐ ω ∂P, ∃ h : Plane → ℝ, Integrable h (Clock.spaceTime T) ∧
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), ⇑(g ω r) =ᵐ[volume] fun z => h (r,z)
  representative : ∀ᵐ ω ∂P, AEStronglyMeasurable (y ω) (Clock.spaceTime T) ∧
    ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      ⇑(Spatial.source (domProof δ hδ) 0 r (g ω)) =ᵐ[volume] fun z => y ω (r,z)

theorem density_data (P : Measure Ω) (T : ℝ≥0) (hδ : ValidDomain δ) (I : Inserts F n) (k : ℕ) :
    DensityData P F T hδ (fun ω => forcing hδ I ω k) (spread hδ k I) := by
  refine ⟨forcing_joint hδ I k,fun r _ => forcing_adapted hδ I k r,
    ae_of_all _ (fun ω => ae_of_all _ (forcing_support hδ I ω k)),
    ae_of_all _ (fun ω => ⟨forcing_meas hδ I ω k,forcing_mem hδ T I ω k⟩),
    Spread.forcing_version hδ T I P k,?_,?_⟩
  · exact ae_of_all _ fun ω => ⟨_,pulse_mass hδ I ω k T,ae_of_all _ (Spread.forcing_ae hδ I ω k)⟩
  filter_upwards with ω
  refine ⟨(Spread.spread_meas hδ k I ω).aestronglyMeasurable,?_⟩
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simpa only [Real.coe_toNNReal _ hr.1.le] using spread_source hδ I ω k r.toNNReal

def StartRead (hδ : ValidDomain δ) (x : Ω → H) (t : ℝ≥0) (h₂ : MemLp f 2 volume)
    (ω : Ω) := ⟪h₂.toLp _,op hδ 0 t (x ω)⟫

def DensityRead (B : Integral P F T) (hδ : ValidDomain δ) (x : Ω → H) (g : Ω → ℝ → H)
    (b v : ScalarField Ω) (t : ℝ≥0) (h₂ : MemLp f 2 volume) (ω : Ω) :=
  StartRead hδ x t h₂ ω + ⟪h₂.toLp _,Spatial.source (domProof δ hδ) 0 t (g ω)⟫ +
    B.scalar (testField (spatialDomain δ) (analyticRows δ hδ) f t b v) t ω

def ImpulseRead (B : Integral P F T) (hδ : ValidDomain δ) (x : Ω → H) (I : Inserts F n)
    (b v : ScalarField Ω) (t : ℝ≥0) (h₂ : MemLp f 2 volume) :=
  tested B (analyticRows δ hδ) (spatialDomain δ) b v (StartRead hδ x t h₂) δ I t f

def Fields (P : Measure Ω) (T : ℝ≥0) (δ δ' : Domain) (v v' : ScalarField Ω) : Prop :=
  ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice (onD (spatialDomain δ) v) ω p ∧
    slice (onD (spatialDomain δ) v) ω p ≤ slice (onD (spatialDomain δ') v') ω p

def Tests (P : Measure Ω) (T : ℝ≥0)
    (r r' : ℝ≥0 → ∀ {f : ℝ → ℝ}, MemLp f 2 volume → Ω → ℝ) : Prop :=
  ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
    (∀ z, 0 ≤ f z) → ∀ h₂ : MemLp f 2 volume, ∀ᵐ ω ∂P, 0 ≤ r t h₂ ω ∧ r t h₂ ω ≤ r' t h₂ ω

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.density_data
