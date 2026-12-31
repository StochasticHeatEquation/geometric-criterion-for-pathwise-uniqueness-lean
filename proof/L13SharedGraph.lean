import L13GraphCut
import MPSharedSteps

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


/-- Independently recover the same cut via the shared refinements of L31. -/
theorem graph_cut_shared (W : Driver P F R) : GraphCut W := by
  apply graph_cut_of_stable W
  intro t σ d hd hσ
  obtain ⟨x,hx⟩ := ito_of_inputs W hd
  obtain ⟨k,y,he,hy,_⟩ := MP.Shared.stop_graph σ hσ hx
  refine ⟨k,inputs_of_ito hy,?_⟩
  intro i
  filter_upwards [he i,MP.support hx i] with r hr hs
  filter_upwards [hr,Lp.coeFn_zero H 2 P] with ω hw hz
  rw [hw]
  by_cases h : r ≤ (σ ω:ℝ)
  · rw [ite_eq_left h,indicator_of_mem (show r ≤ (σ ω:ℝ) ∨ t ≤ σ ω from Or.inl h)]
  rw [ite_eq_right h]
  by_cases hh : t ≤ σ ω
  · rw [indicator_of_mem (show r ≤ (σ ω:ℝ) ∨ t ≤ σ ω from Or.inr hh),
      hs (fun hc => h (hc.2.trans (NNReal.coe_le_coe.mpr hh))),hz]
    rfl
  rw [indicator_of_notMem (show ¬(r ≤ (σ ω:ℝ) ∨ t ≤ σ ω) from not_or.mpr ⟨h,hh⟩)]

theorem Mild.shared_formula (u : Mild B hs he T hD g b X v)
    (hb : Multiplier F U b L) (hw : PredictableField F w) (heq : SourceRep P T g w)
    (hσ : IsStoppingTime F (liftTime σ)) (h : Bound T (X 0) v w σ n) :
    ∃ Z, Formula B hs he T hD g b X Z σ :=
  u.formula hb hw heq (graph_local _) (graph_cut_shared _) hσ h

end AnyRank.Caps
#print axioms AnyRank.Caps.graph_cut_shared
#print axioms AnyRank.Caps.Mild.shared_formula
