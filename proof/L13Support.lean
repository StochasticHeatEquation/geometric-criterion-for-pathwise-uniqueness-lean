import L13ReadState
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

lemma test_restrict (hδ : ValidDomain δ) (hb : Multiplier F (spatialDomain δ) b L)
    (v : ScalarField Ω) (t : ℝ≥0) (f : ℝ → ℝ) :
    testField (spatialDomain δ) (analyticRows δ hδ) ((spatialDomain δ).indicator f) t b v =
    testField (spatialDomain δ) (analyticRows δ hδ) f t b v := by
  funext s ω z
  by_cases hz : z ∈ spatialDomain δ
  · simp only [testField,propTest]
    split_ifs
    · rw [indicator_of_mem hz]
    · congr 1
      apply setIntegral_congr_fun (spatialDomain_meas δ)
      intro y hy
      simp only [indicator_of_mem hy]
    · rfl
  simp [testField,hb.supp _ _ _ hz]

lemma reads_supported (hr : Reads a W T hδ b v Y) (hb : Multiplier F (spatialDomain δ) b L)
    (ht : t ≤ T) : ∀ᵐ ω ∂P, mask δ (Y t ω) = Y t ω := by
  have he : ∀ᵐ ω ∂P, True → mask δ (Y t ω) = Y t ω := by
    apply by_tests (l:=ae P) (A:=fun ω => mask δ (Y t ω)) (B:=Y t) (p:=fun _ => True)
    intro f M hf hm h₂
    have hd := spatialDomain_meas δ
    have hu := h₂.indicator hd.nullMeasurableSet
    have hb' : ∀ z, ‖(spatialDomain δ).indicator f z‖ ≤ M := by
      intro z
      by_cases hz : z ∈ spatialDomain δ
      · rw [indicator_of_mem hz]; exact hm z
      rw [indicator_of_notMem hz,norm_zero]
      exact (norm_nonneg _).trans (hm z)
    have h₁ := hr t ht _ M (hf.indicator hd) hb' hu
    rw [test_restrict _ hb] at h₁
    filter_upwards [h₁,hr t ht f M hf hm h₂] with ω h1 h2 _
    refine Eq.trans ?_ (h1.trans h2.symm)
    rw [L2.inner_def,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [h₂.coeFn_toLp,hu.coeFn_toLp,mask_ae δ (Y t ω)] with z hz hz' he
    rw [Real.inner_apply,Real.inner_apply,hz,hz',he]
    by_cases h : z ∈ spatialDomain δ <;> simp [h]
  exact he.mono fun _ h => h trivial

lemma op_supported (hδ : ValidDomain δ) (hs : s < t) (h : H) :
    mask δ (op hδ s t h) = op hδ s t h := by
  apply Lp.ext
  filter_upwards [mask_ae δ (op hδ s t h),Analytic.formula hδ hs h] with z hz he
  rw [hz]
  by_cases hy : z ∈ spatialDomain δ
  · rw [indicator_of_mem hy]
  rw [indicator_of_notMem hy,he]
  simp only [analyticKernel_symm δ _ z,Analytic.kernel_support δ hy,zero_mul,integral_zero]

lemma drift_supported {ω : Ω} (hδ : ValidDomain δ) (hg : AnyRank.Caps.Regular T (g ω)) (ht : t ≤ T) :
    mask δ (drift hδ 0 t (g ω)) = drift hδ 0 t (g ω) := by
  rw [drift_eq,← (mask δ).integral_comp_comm (hg.mem hδ 0 t ht t)]
  apply integral_congr_ae
  filter_upwards [time_lt t] with r hr
  exact op_supported hδ hr _

end Bridge
end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Bridge.reads_supported
#print axioms OrderChain.StabilityB.Bridge.drift_supported
