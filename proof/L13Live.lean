import L13GateAt
import L13Cuts

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace AnyRank.Stability
namespace AnyRank.Caps
open AnyRank.Refinement
open Unified.Group16Stop
open AnyRank.Coordinate (inc term term_ae past_inner terms_inner)
open OrderChain.Rank (H)
set_option maxHeartbeats 800000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b r q : ℝ≥0} {W : Driver P F R}
   {x y : Ω → H}

variable {c d : Fin R.width → Time P}


open AnyRank.MP (Live)
variable {σ : Ω → ℝ≥0}


lemma Inputs.live (h : Inputs (R:=R) F t c) (hs : IsStoppingTime F (liftTime σ))
    (L : Finset ℚ) :
    ∃ d : Fin R.width → Time P, Inputs (R:=R) F t d ∧
      ∀ i, Cuts P (fun z => {ω | Live L t σ z ω}) (c i) (d i) := by
  classical
  induction L using Finset.induction_on with
  | empty =>
    exact ⟨_,h,fun i => ae_of_all _ fun z => ae_of_all _ fun ω =>
      (indicator_of_mem (show Live ∅ t σ z ω by simp [Live]) _).symm⟩
  | @insert j L hj ih =>
    obtain ⟨u,hu,he⟩ := ih
    let q := (j:ℝ).toNNReal
    by_cases hq : q < t
    · let A := {ω | q < σ ω}
      have ha : MeasurableSet[F q] A := Cross.live_meas σ hs q
      have hx (p : Sample R P F 0 t) : ∃ e : Sample R P F 0 t, ∀ i,
          Cuts P (fun z => {ω | (q:ℝ) < z → ω ∈ A}) (input p i) (input e i) :=
        ⟨_,fun i => gate_at p hq.le ha i⟩
      obtain ⟨e,he',hm⟩ := hu.cuts hx
      refine ⟨_,he',?_⟩
      intro i
      filter_upwards [he i,hm i] with z hz hm'
      filter_upwards [hz,hm'] with ω hw hw'
      have hiff : Live (insert j L) t σ z ω ↔ ((q:ℝ) < z → ω ∈ A) ∧ Live L t σ z ω := by
        simp only [Live,Finset.forall_mem_insert,A,mem_ofPred_eq,q] at *
        grind
      rw [hw']
      simp only [indicator,mem_ofPred_eq,hw]
      split_ifs <;> grind
    refine ⟨u,hu,?_⟩
    have hh : ∀ z, {ω | Live (insert j L) t σ z ω} = {ω | Live L t σ z ω} := by
      intro z
      ext ω
      have hj' : ¬(j:ℝ).toNNReal < t := hq
      simp [Live,Finset.forall_mem_insert,hj']
    intro i
    simp_rw [hh]
    exact he i

theorem Inputs.stopped (h : Inputs (R:=R) F t c)
    (hs : IsStoppingTime F (liftTime σ)) :
    ∃ d : Fin R.width → Time P, Inputs (R:=R) F t d ∧
      ∀ i, Cuts P (fun z => {ω | z ≤ (σ ω:ℝ) ∨ t ≤ σ ω}) (c i) (d i) := by
  obtain ⟨L,hL⟩ := MP.sweep
  choose u hu he using fun n => h.live hs (L n)
  have lim (i) : ∃ a : Time P, Tendsto (fun n => u n i) atTop (𝓝 a) ∧
      Cuts P (fun z => {ω | z ≤ (σ ω:ℝ) ∨ t ≤ σ ω}) (c i) a := by
    let M := fun z ω => ‖c i z ω‖ ^ 2
    have hM : Integrable (fun z => ∫ ω, M z ω ∂P) := by
      unfold M
      simp_rw [← Innovations.sqnorm]
      exact integrable_sq _
    refine input_completion (Y:=fun z => {ω | z ≤ (σ ω:ℝ) ∨ t ≤ σ ω}.indicator (c i z))
      (M:=M) (Eventually.of_forall fun _ => integrable_sq _) hM ?_ ?_
    · intro n
      filter_upwards [he n i] with z hz
      filter_upwards [hz] with ω hw
      rw [hw]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_indicator_le_norm_self _ _) _
    filter_upwards [ae_all_iff.mpr fun n => he n i] with z hz
    filter_upwards [ae_all_iff.mpr hz] with ω hw
    apply tendsto_const_nhds.congr'
    by_cases hgood : z ≤ (σ ω:ℝ) ∨ t ≤ σ ω
    · filter_upwards with n
      have hmem : Live (L n) t σ z ω := by
        intro j _ h₁ h₂
        rcases hgood with h₃|h₃
        · exact NNReal.coe_lt_coe.mp (h₂.trans_le h₃)
        exact h₁.trans_le h₃
      rw [hw,indicator_of_mem hgood,indicator_of_mem hmem]
    have hbad := hgood
    push Not at hbad
    filter_upwards [MP.exhaust hL hbad.1 hbad.2] with n hn
    rw [hw,indicator_of_notMem hgood,indicator_of_notMem hn]
  choose d hd hd' using lim
  exact ⟨d,inputs_limit hu hd,hd'⟩

end AnyRank.Caps
#print axioms AnyRank.Caps.Inputs.stopped
