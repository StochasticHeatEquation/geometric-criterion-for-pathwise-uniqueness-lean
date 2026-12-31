import L13PhysicalPair
import L13BorelRead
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

def stripPair (hδ : ValidDomain δ) (w : Plane → ℝ) (t : ℝ≥0) (f : ℝ → ℝ) :=
  ∫ p, w p * propTest (spatialDomain δ) (analyticRows δ hδ) f t p.1.toNNReal p.2 ∂Clock.spaceTime t

lemma stripPair_mem (hδ : ValidDomain δ) {w : Plane → ℝ} (hw : Integrable w (Clock.spaceTime t))
    (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) :
    Integrable (fun p => w p * propTest (spatialDomain δ) (analyticRows δ hδ)
      f t p.1.toNNReal p.2) (Clock.spaceTime t) :=
  hw.mul_bdd (((test_meas (analyticRows δ hδ) hf t (spatialDomain δ)).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable)
    (ae_of_all _ fun p => test_bound (domProof δ hδ) (spatialDomain_meas δ) hm t _ _)

lemma stripPair_eq (hδ : ValidDomain δ) {w : Plane → ℝ} {ω : Ω}
    (hw : Integrable w (Clock.spaceTime t)) (hg : ∀ᵐ r ∂volume.restrict (Ioc (0:ℝ) (t:ℝ)),
      ⇑(g ω r) =ᵐ[volume] fun z => w (r,z))
    (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) :
    stripPair hδ w t f = densityIntegral δ g t f ω := by
  have hi := stripPair_mem hδ hw hf hm
  unfold stripPair Clock.spaceTime
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards [hg,time_lt t] with r hr hl
  apply integral_congr_ae
  filter_upwards [hr] with z hz
  rw [hz,prop_before hδ hl,canonical_test_analytic δ hδ hl]
  rfl

lemma stripPair_limit (hδ : ValidDomain δ) {w : Plane → ℝ} (hw : Integrable w (Clock.spaceTime t))
    (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) :
    Tendsto (fun k => stripPair hδ w t (trunc f k)) atTop (𝓝 (stripPair hδ w t f)) := by
  unfold stripPair
  refine tendsto_integral_of_dominated_convergence (fun p => ‖w p‖ * M)
    (fun k => (stripPair_mem hδ hw (trunc_meas hf k) (trunc_le hm k)).aestronglyMeasurable)
    (hw.norm.mul_const M) ?_ ?_
  · intro k
    filter_upwards with p
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (test_bound (domProof δ hδ) (spatialDomain_meas δ)
      (trunc_le hm k) t _ _) (norm_nonneg _)
  exact ae_of_all _ fun p => tendsto_const_nhds.mul
    (row_limit (domProof δ hδ) (spatialDomain_meas δ) hf hm t _ _)

lemma densityIntegral_limit (hδ : ValidDomain δ) (hg : DensityData P F T hδ g y)
    (ht : t ≤ T) (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) :
    ReadLimit P (densityIntegral δ g t) f := by
  filter_upwards [hg.mass] with ω hw
  obtain ⟨w,hw,he⟩ := hw
  have hle : Clock.spaceTime t ≤ Clock.spaceTime T := by
    rw [spaceTime_eq,spaceTime_eq]
    exact Measure.restrict_mono (preimage_mono (Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr ht))) le_rfl
  have hv := hw.mono_measure hle
  have hr := he.filter_mono (ae_mono (time_le ht))
  rw [← stripPair_eq hδ hv hr hf hm]
  exact (stripPair_limit hδ hv hf hm).congr' (Eventually.of_forall fun k =>
    stripPair_eq hδ hv hr (trunc_meas hf k) (trunc_le hm k))

def forcingState (δ : Domain) (μ : Start Ω) (g : Ω → ℝ → H) (I : Inserts F n) (t : ℝ≥0)
    (f : ℝ → ℝ) (ω : Ω) :=
  densityIntegral δ g t f ω + ((∫ z, stableTest δ t f (0,z) ∂(μ ω).toMeasure) + echo δ I ω t f)

theorem forcingState_limit (hδ : ValidDomain δ) (μ : Start Ω) (I : Inserts F n)
    (hg : DensityData P F T hδ g y) (ht : t ≤ T) (hf : Measurable f) (hm : ∀ z, ‖f z‖ ≤ M) :
    ReadLimit P (forcingState δ μ g I t) f := by
  filter_upwards [densityIntegral_limit hδ hg ht hf hm] with ω hw
  exact hw.add ((atom_limit hδ (show (0:ℝ≥0) ≤ t from bot_le) hf hm (μ ω)).add
    (echo_limit hδ hf hm I ω t))

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.forcingState_limit
