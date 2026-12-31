import L13ScalarOrder16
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

open AnyRank.Caps.Channel (Direct onWhite spatialProfile direct_at_time direct_space_time)
open OrderChain.Smooth (Frame)
variable {a : Frame} {c : ScalarField Ω} {X Y : ℝ≥0 → Ω → H}

namespace Bridge
open AnyRank.Caps (asRow Inputs RepresentsInput)
open AnyRank.Refinement (Ito Time)
open AnyRank (represents)
open OrderChain.Coordinate (inc slab)
open OrderChain.SpatialInput (project)
variable {U₀ : Set ℝ} {L₀ : ℝ}

variable {k : Fin a.width → Time P} {Z : Ω → H}

open AnyRank.Caps (ito_of_inputs asRow_eq)
open OrderChain.Smooth (frame strong)
open OrderChain.Analytic (mask_ae)
variable {w : ScalarField Ω}

open AnyRank.Caps (residual drift drift_eq noise_zero)

open AnyRank.Caps (asRow_meas)
variable {ρ ρ' : Ω → Plane → ℝ} {ξ : Plane → ℝ} {ν : Start Ω}

/-- Restrict raw on-domain data before taking any spatial section. -/
def extend (D : Set ℝ) (ρ : Ω → Plane → ℝ) (ω : Ω) :=
  (Prod.snd ⁻¹' D : Set Plane).indicator (ρ ω)

lemma extend_scalar
    (hj : Measurable (Function.uncurry ρ))
    (ha : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), ∀ z ∈ spatialDomain δ,
      Measurable[F r.toNNReal] (fun ω => ρ ω (r,z)))
    (hm : ∀ᵐ ω ∂P, Integrable (ρ ω) (strip T (spatialDomain δ)))
    (hs : ∀ᵐ ω ∂P, MemLp (ρ ω) 2 (strip T (spatialDomain δ))) :
    ScalarData P F T δ (extend (spatialDomain δ) ρ) := by
  let D := spatialDomain δ
  have hd := spatialDomain_meas δ
  have he : MeasurableSet (Prod.snd ⁻¹' D : Set Plane) := measurable_snd hd
  rw [strip_eq hd] at hm hs
  refine ⟨?_,?_,?_,?_,?_⟩
  · exact hj.indicator (he.preimage measurable_snd)
  · intro r hr z
    by_cases hz : z ∈ D
    · simpa only [extend,indicator_of_mem
        (show (r,z) ∈ (Prod.snd ⁻¹' spatialDomain δ : Set Plane) from hz)] using ha r hr z hz
    simp only [extend,indicator_of_notMem
      (show (r,z) ∉ (Prod.snd ⁻¹' spatialDomain δ : Set Plane) from hz)]
    exact measurable_const
  · exact ae_of_all _ fun ω => ae_of_all _ fun p hp =>
      indicator_of_notMem (show p ∉ (Prod.snd ⁻¹' D : Set Plane) from hp) _
  · filter_upwards [hm] with ω hw
    exact IntegrableOn.integrable_indicator hw he
  filter_upwards [hs] with ω hw
  exact (memLp_indicator_iff_restrict he.nullMeasurableSet).mpr hw

lemma inserted_support
    (hi : ∀ᵐ ω ∂P, ∀ i, I.time i ω ≤ (T:WithTop ℝ≥0) →
      ∀ᵐ z ∂(I.mass i ω).toMeasure, z ∈ spatialDomain δ) :
    ∀ t, t ≤ T → SupportedAt P δ I t := by
  intro t ht
  filter_upwards [hi] with ω hw i hi'
  exact hw i (hi'.le.trans (WithTop.coe_le_coe.mpr ht))

theorem scalar_positive (W : WhiteNoise P F)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hG : ∀ k, GraphRead (frame k) W) (hI : ∀ k, HeatInputs (frame k) P F)
    (hR : ∀ k, PastRows (frame k) W)
    (hg : ScalarData P F T δ ρ)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    (hμ : Measurable[F 0] μ) (hμD : ∀ᵐ ω ∂P, ∀ᵐ z ∂(μ ω).toMeasure, z ∈ spatialDomain δ)
    (hs : ∀ t, t ≤ T → SupportedAt P δ I t)
    (hv : Driven (WalshLine.integral W T) (spatialDomain δ) (stableHeat δ) b v
      (fun ω p => duhamelScalar δ (ρ ω) p + (Spread.early hδ p ((0:ℝ≥0):Impulse.Time)
        (μ ω) + raw hδ I ω p))) :
    (∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ slice (onD (spatialDomain δ) v) ω p) ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      (∀ z, 0 ≤ f z) → ∀ᵐ ω ∂P, 0 ≤ value (WalshLine.integral W T) hδ μ ρ I b v t f ω := by
  have hh : OrderedImpulses P T I I := ae_of_all _ fun _ _ _ _ => le_rfl
  have H := scalar_order W hδ hδ (Subset.refl _) hb hb (fun _ _ _ _ => rfl) hG hI hR hg hg
    (ho.mono fun _ h => h.mono fun _ h' => ⟨h',le_rfl⟩) hμ hμ hμD hμD
    (ae_of_all _ fun _ => le_rfl) hs hs hh hv hv
  refine ⟨H.1.mono (fun _ h => h.mono fun _ h' => h'.1),?_⟩
  intro t ht f M hf hm hp
  exact (H.2 t ht f M hf hm hp).mono fun _ h => h.1

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.scalar_positive
