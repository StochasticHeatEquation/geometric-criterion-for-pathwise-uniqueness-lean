import L13Energy

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Unified.Conv
namespace AnyRank.Caps
open scoped AnyRank.Stability
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
open Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16.Unique
open OrderChain.Analytic (domProof diagonal domination)
open OrderChain.Rank (H)
open AnyRank.Innovations (Solution)
set_option maxHeartbeats 750000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {v v' b : ScalarField Ω} {D E : Domain}
  {L : ℝ} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {hD : ValidDomain D} {hE : ValidDomain E}
  {N : ℕ} {β : Fin N → ℝ≥0 → Ω → ℝ} {e : Fin N → ℝ → ℝ}
  {g k : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H}


variable {B : Brownian P F β} {hs : Smooth e} {he : ∀ i, ∃ C, ∀ y, |e i y| ≤ C}
  {σ : Ω → ℝ≥0} {w w' : ScalarField Ω} {Z : ℝ≥0 → Ω → H}
open OrderChain.Spatial (heat source)
open AnyRank.Refinement (Time Ito innovation)

open OrderChain.Analytic (op op_comp mask time_limit)
open AnyRank.Refinement (Closed Random part part_ae applyTime)
open AnyRank.Innovations (sqnorm)
variable {R : Profile} {W : Driver P F R} {s : ℝ≥0}

variable {u : ℕ → ℝ≥0} {U : Set ℝ} {n : ℕ}
  {c : ℝ≥0 → Fin R.width → Time P}


theorem input_limit (hc : ∀ t, t ≤ T → RepresentsInput (R:=R) hD b X 0 t (c t))
    {M : ℝ × Ω → ℝ} (h : EnergyBound P R hD T b X M)
    (i : Fin R.width) (ht : t ≤ T) (hu : ∀ n, u n ≤ T)
    (hl : Tendsto u atTop (𝓝 t)) : Tendsto (fun n => c (u n) i) atTop (𝓝 (c t i)) := by
  have hM := (integrable_prod_iff h.1.aestronglyMeasurable).mp h.1
  have hb (s) (hs : s ≤ T) : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ‖c s i r ω‖ ^ 2 ≤ M (r,ω) := by
    filter_upwards [hc s hs i,h.2 s hs i] with r hc' h'
    filter_upwards [hc',h'] with ω hw hw'
    rwa [hw]
  have hb' (s) (hs : s ≤ T) : ∀ᵐ r ∂volume, ‖c s i r‖ ^ 2 ≤ ∫ ω, M (r,ω) ∂P := by
    filter_upwards [hM.1,hb s hs] with r hr hh
    rw [sqnorm]
    exact integral_mono_ae (integrable_sq _) hr hh
  refine sq_limit h.1.integral_prod_left (fun n => hb' _ (hu n)) (hb' _ ht) ?_
  have hp : ∀ᵐ r ∂volume, r ≠ (t:ℝ) := by simp [ae_iff]
  filter_upwards [hp,hM.1,hb t ht,hc t ht i,ae_all_iff.mpr fun n => hb _ (hu n),
    ae_all_iff.mpr fun n => hc _ (hu n) i] with r hr hM' ht' hc' hu' hcu
  refine sq_limit hM' hu' ht' ?_
  filter_upwards [hc',ae_all_iff.mpr hcu] with ω hw h'
  rw [hw]
  exact (integrand_limit R hD b X i hl hr ω).congr'
    (Eventually.of_forall fun n => (h' n).symm)

theorem noise_continuous (hc : ∀ t, t ≤ T → RepresentsInput (R:=R) hD b X 0 t (c t))
    {M : ℝ × Ω → ℝ} (h : EnergyBound P R hD T b X M)
    {f : ℝ≥0 → Random P} (hf : ∀ t, t ≤ T → Closed W 0 t (c t) (f t)) :
    ContinuousOn f (Icc 0 T) := by
  refine continuous_of_limit f fun t ht u hu hl => ?_
  exact (hf _ ht).limit (fun n => hf _ (hu n)) fun i => input_limit hc h i ht hu hl

end AnyRank.Caps
#print axioms AnyRank.Caps.input_limit
#print axioms AnyRank.Caps.noise_continuous
