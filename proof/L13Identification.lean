import L13ChannelOrder
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 960000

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

def Identified (a : Frame) (W : WhiteNoise P F) (T : ℝ≥0) (hδ : ValidDomain δ)
    (b c : ScalarField Ω) : Prop :=
  ∀ (x : Ω → H) (d : Ω → Plane → ℝ) (g : Ω → ℝ → H)
    (y : Ω → Plane → ℝ) (u : ScalarField Ω),
    StartData P F T hδ x d → DensityData P F T hδ g y →
    Driven (SpatialInput.integral a W T) (spatialDomain δ) (stableHeat δ) b u
      (fun ω p => d ω p + y ω p) →
    ∃ X w, X 0 = x ∧ Direct (onWhite a W) T hδ g c X (onD (spatialDomain δ) u) w ∧
    ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
      ∀ h₂ : MemLp f 2 volume,
        DensityRead (SpatialInput.integral a W T) hδ x g b u t h₂ =ᵐ[P]
          fun ω => ⟪h₂.toLp _,X t ω⟫

lemma read_pos (h₂ : MemLp f 2 volume) (hp : ∀ z, 0 ≤ f z)
    (v : H) (h : 0 ≤ v) : 0 ≤ ⟪h₂.toLp _,v⟫ := by
  rw [L2.inner_def]
  apply integral_nonneg_of_ae
  filter_upwards [h₂.coeFn_toLp,(Lp.coeFn_nonneg v).mpr h] with z hz hv
  rw [Real.inner_apply,hz]
  exact mul_nonneg (hp z) hv

lemma read_order (h₂ : MemLp f 2 volume) (hp : ∀ z, 0 ≤ f z)
    {v v' : H} (h : 0 ≤ v ∧ v ≤ v') :
    0 ≤ ⟪h₂.toLp _,v⟫ ∧ ⟪h₂.toLp _,v⟫ ≤ ⟪h₂.toLp _,v'⟫ := by
  refine ⟨read_pos h₂ hp v h.1,sub_nonneg.mp ?_⟩
  rw [← inner_sub_right]
  exact read_pos h₂ hp (v'-v) (sub_nonneg.mpr h.2)

theorem density_of_identified (hsub : spatialDomain δ ⊆ spatialDomain δ')
    (hb' : Multiplier F (spatialDomain δ') b' L')
    (h : Identified a W T hδ b b') (h' : Identified a W T hδ' b' b') :
    DensityComparison (SpatialInput.integral a W T) hδ hδ' b b' := by
  intro x x' d d' g g' y y' u u' hx hx' hg hg' ho hs hu hu'
  obtain ⟨X,w,h₀,hX,hr⟩ := h x d g y u hx hg hu
  obtain ⟨Y,w',h₀',hY,hr'⟩ := h' x' d' g' y' u' hx' hg' hu'
  subst x
  subst x'
  refine ⟨direct_space_time hb' hsub hX hY ho hs,?_⟩
  intro t ht f M hf hm hp h₂
  filter_upwards [direct_at_time hb' hsub hX hY ho hs ht,hr t ht f M hf hm h₂,hr' t ht f M hf hm h₂]
    with ω hw he he'
  rw [he,he']
  exact read_order h₂ hp hw

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.density_of_identified
