import L13Canon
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

def Reads (a : Frame) (W : WhiteNoise P F) (T : ℝ≥0) (hδ : ValidDomain δ)
    (b v : ScalarField Ω) (Y : ℝ≥0 → Ω → H) : Prop :=
  ∀ t, t ≤ T → ∀ (f : ℝ → ℝ) (M : ℝ), Measurable f → (∀ z, ‖f z‖ ≤ M) →
    ∀ h₂ : MemLp f 2 volume,
    ∀ᵐ ω ∂P, ⟪h₂.toLp _,Y t ω⟫ = (SpatialInput.integral a W T).scalar
      (testField (spatialDomain δ) (analyticRows δ hδ) f t b v) t ω

theorem read_exists (hG : GraphRead a W) (hC : CoordinatePair a P F) (hI : HeatInputs a P F)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hc : Multiplier F U₀ c L₀) (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = c s ω z)
    (hv : Group16Stop.FieldL2 P F T v) :
    ∃ Y, Y 0 = 0 ∧ Reads a W T hδ b v Y := by
  classical
  let u := onD (spatialDomain δ) v
  have hu : Group16Stop.FieldL2 P F T u := domain_maps (spatialDomain_meas δ) hv
  let τ := AnyRank.Caps.stop T (fun _ : Ω => (0:H)) u u
  have hs (n) : IsStoppingTime F (liftTime (τ n)) :=
    AnyRank.Caps.stop_stop measurable_const hu.pred hu.pred T n
  have hB (n) := AnyRank.Caps.bound (T:=T) (x:=fun _ : Ω => (0:H))
    (v:=u) (w:=u) (σ:=τ n) n (fun _ => le_rfl)
  have hcov : ∀ᵐ ω ∂P, ∃ n, τ n ω = T := by
    filter_upwards [AnyRank.Caps.cover (fun _ : Ω => (0:H)) hu hu] with ω hω
    exact hω.exists
  let j := fun ω => if h : ∃ n, τ n ω = T then Nat.find h else 0
  have hj : ∀ᵐ ω ∂P, τ (j ω) ω = T := by
    filter_upwards [hcov] with ω hω
    simp only [j,dif_pos hω]
    exact Nat.find_spec hω
  have hz (n : ℕ) (t : ℝ≥0) : ∃ Z : Ω → H, t ≤ T →
      ∃ k : Fin a.width → Time P,
      RepresentsInput (R:=spatialProfile a) hδ (stopField (liftTime (τ n)) c) (canon u) 0 t k ∧
      Ito (spatialProfile a) (onWhite a W) 0 t k Z := by
    by_cases ht : t ≤ T
    · obtain ⟨k,hk,hi⟩ := hI T δ hδ U₀ L₀ c u (canon u) (τ n) n hc hu (canon_rep hu)
        (hs n) (hB n).field t ht
      obtain ⟨Z,hZ⟩ := ito_of_inputs (onWhite a W) hi
      exact ⟨Z, fun _ => ⟨k,hk,hZ⟩⟩
    exact ⟨0,fun ht' => False.elim (ht ht')⟩
  choose Z hZ using hz
  let Y := fun t ω => if t = 0 then (0:H) else Z (j ω) t ω
  refine ⟨Y,by funext ω; simp [Y],?_⟩
  intro t ht f M hf hm h₂
  have hr (n) : ∀ᵐ ω ∂P, t ≤ τ n ω →
      ⟪h₂.toLp _,Z n t ω⟫ = (SpatialInput.integral a W T).scalar
      (testField (spatialDomain δ) (analyticRows δ hδ) f t b v) t ω := by
    obtain ⟨k,hk,hz⟩ := hZ n t ht
    exact graph_scalar hG hC hδ hb hc hsame hv (canon_rep hu) (hs n) ht hk hz hf hm h₂
  have h0 (n) : Z n 0 =ᵐ[P] fun _ => 0 := by
    obtain ⟨k,hk,hz⟩ := hZ n 0 bot_le
    exact noise_zero hk hz
  filter_upwards [hj,ae_all_iff.mpr hr,ae_all_iff.mpr h0] with ω he h' h0'
  have hh : Y t ω = Z (j ω) t ω := by
    by_cases h : t = 0
    · subst t
      simpa only [Y,if_true] using (h0' (j ω)).symm
    simp [Y,h]
  rw [hh]
  exact h' _ (by rw [he]; exact ht)

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.read_exists
