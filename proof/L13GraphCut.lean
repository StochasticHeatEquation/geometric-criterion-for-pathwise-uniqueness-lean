import L13Cuts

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


open AnyRank.Refinement
variable {τ : Ω → ℝ≥0}

lemma obs_cut (hD : ValidDomain D) (R : Profile) (b : ScalarField Ω)
    (X : ℝ≥0 → Ω → H) (σ τ : Ω → ℝ≥0) (t : ℝ≥0) (i : Fin R.width) (z : ℝ) (ω : Ω) :
    {ω | z ≤ (σ ω:ℝ) ∨ t ≤ σ ω}.indicator
      (Innovations.integrand R (domProof D hD) (stopField (liftTime τ) b) X 0 t i z) ω =
    {ω | z ≤ (τ ω:ℝ) ∨ t ≤ τ ω}.indicator
      (Innovations.integrand R (domProof D hD) (stopField (liftTime σ) b) X 0 t i z) ω := by
  by_cases h : z ∈ Ioc ((0:ℝ≥0):ℝ) (t:ℝ)
  · have hz := Real.toNNReal_pos.mpr h.1
    have hh (ρ : Ω → ℝ≥0) : (z ≤ (ρ ω:ℝ) ∨ t ≤ ρ ω) ↔ z ≤ (ρ ω:ℝ) :=
      ⟨fun h' => h'.elim id fun ht => h.2.trans (NNReal.coe_le_coe.mpr ht),Or.inl⟩
    simp only [indicator,mem_ofPred_eq,hh,Innovations.integrand,ite_eq_left h,
      stopField,hz,true_and,liftTime,WithTop.coe_le_coe,Real.toNNReal_le_iff_le_coe]
    by_cases hs : z ≤ (σ ω:ℝ) <;> by_cases ht : z ≤ (τ ω:ℝ) <;>
      simp only [hs,ht,ite_false,ite_true,mul_zero,zero_mul,act_zero,map_zero]
  simp only [indicator,Innovations.integrand,ite_eq_right h,ite_self]

def StableInputs (R : Profile) (P : Measure Ω) (F : Filtration ℝ≥0 m) : Prop :=
  ∀ {t : ℝ≥0} {σ : Ω → ℝ≥0} {d : Fin R.width → Time P},
  Inputs (R:=R) F t d → IsStoppingTime F (liftTime σ) →
    ∃ f : Fin R.width → Time P, Inputs (R:=R) F t f ∧
      ∀ i, Cuts P (fun z => {ω | z ≤ (σ ω:ℝ) ∨ t ≤ σ ω}) (d i) (f i)

theorem graph_cut_of_stable (W : Driver P F R) (hs : StableInputs R P F) :
    GraphCut W := by
  intro D hD b X t T σ M ρ ht hσ hm _ hcover hl
  let Y := fun i => Innovations.integrand R (domProof D hD) (stopField (liftTime σ) b) X 0 t i
  have hh (j) : ∃ d : Fin R.width → Time P, Inputs (R:=R) F t d ∧
      ∀ i, ∀ᵐ z ∂volume, ∀ᵐ ω ∂P, d i z ω =
        {ω | z ≤ (ρ j ω:ℝ) ∨ t ≤ ρ j ω}.indicator (Y i z) ω := by
    obtain ⟨c,y,hc,hy⟩ := hl j
    obtain ⟨d,hd,he⟩ := hs (inputs_of_ito hy) hσ
    refine ⟨d,hd,?_⟩
    intro i
    filter_upwards [hc i,he i] with z hz he'
    filter_upwards [hz,he'] with ω hw hω
    unfold Y
    rw [hω,← obs_cut hD R b X σ (ρ j) t i z ω]
    by_cases hm' : ω ∈ {ω | z ≤ (σ ω:ℝ) ∨ t ≤ σ ω}
    · rw [indicator_of_mem hm',indicator_of_mem hm']
      exact hw
    rw [indicator_of_notMem hm',indicator_of_notMem hm']
  choose a ha he using hh
  have hlim (i : Fin R.width) : ∃ d : Time P,
      Tendsto (fun j => a j i) atTop (𝓝 d) ∧ ∀ᵐ z ∂volume, ⇑(d z) =ᵐ[P] Y i z := by
    refine input_completion (M:=fun z ω => M (z,ω))
      ((integrable_prod_iff hm.1.aestronglyMeasurable).mp hm.1).1 hm.1.integral_prod_left ?_ ?_
    · intro j
      filter_upwards [he j i,hm.2 t ht i] with z hz hb
      filter_upwards [hz,hb] with ω hw hw'
      rw [hw]
      exact (pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) 2).trans hw'
    filter_upwards [ae_all_iff.mpr fun j => he j i] with z hz
    filter_upwards [ae_all_iff.mpr hz,hcover] with ω hw he'
    apply tendsto_const_nhds.congr'
    filter_upwards [he'] with j hj
    rw [hw j,indicator_of_mem (show z ≤ (ρ j ω:ℝ) ∨ t ≤ ρ j ω from Or.inr hj)]
  choose d hd he' using hlim
  obtain ⟨y,hy⟩ := ito_of_inputs W (inputs_limit ha hd)
  exact ⟨d,y,he',hy⟩

end AnyRank.Caps
#print axioms AnyRank.Caps.graph_cut_of_stable
