import L13ImpulseProjected
import L13ProjectedExists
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

lemma add_spatial {a a' : ℝ → H} (hδ : ValidDomain δ)
    (hg : Measurable a) (hg' : Measurable a')
    (hf : MemLp a 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))))
    (hf' : MemLp a' 2 (volume.restrict (Ioc (0:ℝ) (T:ℝ))))
    {s : ℝ} (hs : s ≤ (T:ℝ)) :
    Spatial.source (domProof δ hδ) 0 s (a+a') =
    Spatial.source (domProof δ hδ) 0 s a + Spatial.source (domProof δ hδ) 0 s a' := by
  have hle : volume.restrict (Ioc (0:ℝ) s) ≤ volume.restrict (Ioc (0:ℝ) (T:ℝ)) :=
    Measure.restrict_mono (Ioc_subset_Ioc_right hs) le_rfl
  unfold Spatial.source
  simp only [Pi.add_apply,map_add]
  exact integral_add (Spatial.source_mem (domProof δ hδ) hg (hf.mono_measure hle))
    (Spatial.source_mem (domProof δ hδ) hg' (hf'.mono_measure hle))

theorem DensityData.plus (h : DensityData P F T hδ g y)
    (h' : DensityData P F T hδ g' y') : DensityData P F T hδ (g+g') (y+y') := by
  have hm : Measurable (Function.uncurry (g+g')) := h.measurable.add h'.measurable
  have ha : ∀ r ∈ Ioc (0:ℝ) (T:ℝ), Measurable[F r.toNNReal] (fun ω => (g+g') ω r) :=
    fun r hr => (h.adapted r hr).add (h'.adapted r hr)
  have hd : Density P T (g+g') := by
    filter_upwards [h.square,h'.square] with ω hw hw'
    exact ⟨hw.1.add hw'.1,hw.2.add hw'.2⟩
  refine ⟨hm,ha,?_,hd,source_version hm ha hd,?_,?_⟩
  · filter_upwards [h.supported,h'.supported] with ω hw hw'
    filter_upwards [hw,hw'] with r hr hr'
    rw [Pi.add_apply,Pi.add_apply,map_add,hr,hr']
  · filter_upwards [h.mass,h'.mass] with ω hw hw'
    obtain ⟨w,hw,hr⟩ := hw
    obtain ⟨w',hw',hr'⟩ := hw'
    refine ⟨w+w',hw.add hw',?_⟩
    filter_upwards [hr,hr'] with r he he'
    filter_upwards [he,he',Lp.coeFn_add (g ω r) (g' ω r)] with z hz hz' hp
    simp only [Pi.add_apply,hp,hz,hz']
  filter_upwards [h.representative,h'.representative,h.square,h'.square] with ω hw hw' hf hf'
  refine ⟨hw.1.add hw'.1,?_⟩
  filter_upwards [hw.2,hw'.2,ae_restrict_mem measurableSet_Ioc] with r he he' hr
  rw [Pi.add_apply,add_spatial hδ hf.1 hf'.1 hf.2 hf'.2 hr.2]
  refine (Lp.coeFn_add _ _).trans ?_
  filter_upwards [he,he'] with z hz hz'
  simp only [Pi.add_apply,hz,hz']

lemma zero_start (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : ℝ≥0) (hδ : ValidDomain δ) :
    StartData P F T hδ 0 0 := by
  refine ⟨measurable_const,ae_of_all _ (fun _ => map_zero _),?_⟩
  filter_upwards with ω
  refine ⟨aestronglyMeasurable_const,?_⟩
  filter_upwards with r
  rw [Pi.zero_apply, map_zero]
  exact Lp.coeFn_zero ℝ 2 volume

lemma zero_density (P : Measure Ω) (F : Filtration ℝ≥0 m) [IsProbabilityMeasure P]
    [F.IsComplete P] [F.IsRightContinuous] (T : ℝ≥0) (hδ : ValidDomain δ) :
    DensityData P F T hδ 0 0 := by
  have hd : Density P T (0 : Ω → ℝ → H) :=
    ae_of_all _ fun _ => ⟨measurable_const,MemLp.zero⟩
  refine ⟨measurable_const,fun _ _ => measurable_const,?_,hd,
    source_version measurable_const (fun _ _ => measurable_const) hd,?_,?_⟩
  · exact ae_of_all _ fun _ => ae_of_all _ fun _ => map_zero _
  · exact ae_of_all _ fun _ => ⟨0,integrable_zero _ _ _,ae_of_all _ fun _ => Lp.coeFn_zero ℝ 2 volume⟩
  filter_upwards with ω
  refine ⟨aestronglyMeasurable_const,?_⟩
  filter_upwards with r
  simp only [Spatial.source,Pi.zero_apply,map_zero,integral_zero]
  exact Lp.coeFn_zero ℝ 2 volume

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.DensityData.plus
#print axioms OrderChain.StabilityB.zero_density
