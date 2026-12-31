import L13AddDensity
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

def ordinary (hδ : ValidDomain δ) (g : Ω → ℝ → H) (t : ℝ≥0)
    (h₂ : MemLp f 2 volume) (ω : Ω) := ⟪h₂.toLp _,Spatial.source (domProof δ hδ) 0 t (g ω)⟫

def mixed (B : Integral P F T) (hδ : ValidDomain δ) (g : Ω → ℝ → H) (I : Inserts F n)
    (b v : ScalarField Ω) (t : ℝ≥0) (h₂ : MemLp f 2 volume) :=
  tested B (analyticRows δ hδ) (spatialDomain δ) b v (ordinary hδ g t h₂) δ I t f

lemma read_plus (B : Integral P F T) (hδ : ValidDomain δ) (hg : DensityData P F T hδ g y)
    (I : Inserts F n) (k : ℕ) (b v : ScalarField Ω) (ht : t ≤ T) (h₂ : MemLp f 2 volume) :
    DensityRead B hδ 0 (g + (fun ω => forcing hδ I ω k)) b v t h₂ =ᵐ[P]
      testedPulse B (analyticRows δ hδ) (spatialDomain δ) b v (ordinary hδ g t h₂) hδ I k t h₂ := by
  filter_upwards [hg.square] with ω hw
  simp only [DensityRead,StartRead,ordinary,testedPulse,pulse_reading,Pi.add_apply,
    Pi.zero_apply,map_zero,inner_zero_right,zero_add]
  rw [add_spatial hδ hw.1 (forcing_meas hδ I ω k) hw.2
    (forcing_mem hδ T I ω k) (NNReal.coe_le_coe.mpr ht),inner_add_right]

theorem mixed_order (B : Integral P F T) (ha : ScalarAdapted B)
    (hδ : ValidDomain δ) (hδ' : ValidDomain δ') (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb : Multiplier F (spatialDomain δ) b L) (hb' : Multiplier F (spatialDomain δ') b' L')
    (hc : DensityComparison B hδ hδ' b b')
    (hg : DensityData P F T hδ g y) (hg' : DensityData P F T hδ' g' y')
    (ho : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)), 0 ≤ g ω r ∧ g ω r ≤ g' ω r)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hs' : ∀ t, t ≤ T → SupportedAt P δ' J t) (hi : OrderedImpulses P T I J)
    (hv : Driven B (spatialDomain δ) (stableHeat δ) b v (fun ω p => y ω p + raw hδ I ω p))
    (hv' : Driven B (spatialDomain δ') (stableHeat δ') b' v' (fun ω p => y' ω p + raw hδ' J ω p)) :
    Fields P T δ δ' v v' ∧ Tests P T
      (fun t {_f} h₂ => mixed B hδ g I b v t h₂)
      (fun t {_f} h₂ => mixed B hδ' g' J b' v' t h₂) := by
  obtain ⟨U,hU⟩ := hv.approximate ha hb
  obtain ⟨U',hU'⟩ := hv'.approximate ha hb'
  have hopen (k : ℕ) : ∀ᵐ ω ∂P, ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (T:ℝ)),
      0 ≤ (g + (fun ω => forcing hδ I ω k)) ω r ∧
      (g + (fun ω => forcing hδ I ω k)) ω r ≤ (g' + (fun ω => forcing hδ' J ω k)) ω r := by
    filter_upwards [ho,forcing_order hδ hδ' hsub hi k] with ω h₁ h₂
    filter_upwards [h₁,h₂] with r hr hr'
    exact ⟨add_nonneg hr.1 hr'.1,add_le_add hr.2 hr'.2⟩
  have h k := hc 0 0 0 0 _ _ _ _ (U k) (U' k)
    (zero_start P F T hδ) (zero_start P F T hδ') (hg.plus (density_data P T hδ I k))
    (hg'.plus (density_data P T hδ' J k))
    (ae_of_all _ fun _ => ⟨le_rfl,le_rfl⟩) (hopen k)
    (by simpa only [Pi.zero_apply,Pi.add_apply,zero_add] using hU.approximants k)
    (by simpa only [Pi.zero_apply,Pi.add_apply,zero_add] using hU'.approximants k)
  refine ⟨hU.space_time hU' ha (spatialDomain_meas _) (spatialDomain_meas _) hb hb'
    (fun k => (h k).1),?_⟩
  intro t ht f M hf hm hp h₂
  refine hU.test_order hU' ha (domProof δ hδ) (domProof δ' hδ')
    (spatialDomain_meas _) (spatialDomain_meas _) hb hb' hi (hs t ht) (hs' t ht) hf hm hp h₂ ht
    (q:=ordinary hδ g t h₂) (q':=ordinary hδ' g' t h₂) ?_
  intro k
  filter_upwards [(h k).2 t ht f M hf hm hp h₂,
    read_plus B hδ hg I k b (U k) ht h₂,read_plus B hδ' hg' J k b' (U' k) ht h₂] with ω hw he he'
  rw [← he,← he']
  exact hw

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.mixed_order
