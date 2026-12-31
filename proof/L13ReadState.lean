import L13ReadExists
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

def path (hδ : ValidDomain δ) (x : Ω → H) (g : Ω → ℝ → H)
    (Y : ℝ≥0 → Ω → H) (t : ℝ≥0) (ω : Ω) :=
  op hδ 0 t (x ω) + drift hδ 0 t (g ω) + Y t ω

lemma initial_path (hδ : ValidDomain δ) (x : Ω → H) (g : Ω → ℝ → H)
    (h₀ : Y 0 = 0) : path hδ x g Y 0 = x := by
  funext ω
  simp only [path,drift_eq,Ioc_self,setIntegral_empty,h₀,Pi.zero_apply,add_zero,
    op,Spatial.heat,dite_eq_right (lt_irrefl _),ContinuousLinearMap.id_apply]

lemma residual_path (hδ : ValidDomain δ) (x : Ω → H) (g : Ω → ℝ → H)
    (h₀ : Y 0 = 0) (t : ℝ≥0) (ω : Ω) : residual hδ g (path hδ x g Y) t ω = Y t ω := by
  rw [AnyRank.Caps.residual,initial_path _ _ _ h₀,path]
  abel

theorem identified_of_path (hG : GraphRead a W) (hC : CoordinatePair a P F) (hI : HeatInputs a P F)
    (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (hc : Multiplier F U₀ c L₀) (hsame : ∀ s ω z, z ∈ spatialDomain δ → b s ω z = c s ω z)
    (hr : ∀ (x : Ω → H) (d : Ω → Plane → ℝ) (g : Ω → ℝ → H)
      (y : Ω → Plane → ℝ) (v : ScalarField Ω) (Y : ℝ≥0 → Ω → H),
      StartData P F T hδ x d → DensityData P F T hδ g y →
      Driven (SpatialInput.integral a W T) (spatialDomain δ) (stableHeat δ) b v
        (fun ω p => d ω p + y ω p) →
      Reads a W T hδ b v Y → represents P T (path hδ x g Y) (onD (spatialDomain δ) v)) :
    Identified a W T hδ b c := by
  intro x d g y v hx hg hv
  obtain ⟨Y,h₀,hY⟩ := read_exists hG hC hI hδ hb hc hsame hv.1
  obtain ⟨w,hw,hw'⟩ := hg.version
  have hX := hr x d g y v Y hx hg hv hY
  have hu := domain_maps (spatialDomain_meas δ) hv.1
  have hinit := initial_path hδ x g h₀
  refine ⟨path hδ x g Y,w,hinit,⟨hinit.symm ▸ hx.known,?_,hu,hw,hg.square,hX,hw',?_⟩,?_⟩
  · rw [hinit]
    exact hx.supported
  · intro n σ hs hs' t ht
    obtain ⟨k,hk,hi⟩ := hI T δ hδ U₀ L₀ c _ _ σ n hc hu hX hs hs'.field t ht
    obtain ⟨Z,hz⟩ := ito_of_inputs (onWhite a W) hi
    refine ⟨k,Z,hk,hz,?_⟩
    apply by_tests (l:=ae P) (A:=Z) (B:=residual hδ g (path hδ x g Y) t)
      (p:=fun ω => t ≤ σ ω)
    intro f M hf hm h₂
    filter_upwards [graph_scalar hG hC hδ hb hc hsame hv.1 hX hs ht hk hz hf hm h₂,
      hY t ht f M hf hm h₂] with ω hz' hy he
    rw [residual_path hδ x g h₀]
    exact (hz' he).trans hy.symm
  intro t ht f M hf hm h₂
  filter_upwards [hY t ht f M hf hm h₂] with ω he
  rw [path,inner_add_right,inner_add_right,he]
  rfl

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.identified_of_path
