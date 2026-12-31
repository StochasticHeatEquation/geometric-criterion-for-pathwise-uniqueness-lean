import MPGate
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP
open OrderChain.Rank (H)
open Refinement Coordinate
set_option maxHeartbeats 500000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {W : Driver P F R} {c d : Fin R.width → Time P} {v w : Random P}
  {A E : Set Ω} {q : ℝ≥0}


lemma Simple.post (h : Simple W c v) (ha : MeasurableSet[F q] A) :
    ∃ d w, Simple W d w ∧ (∀ i, Post q A (c i) (d i)) ∧
      ∀ᵐ ω ∂P, ω ∉ A → w ω = 0 := by
  induction h with
  | zero =>
    exact ⟨0,0,.zero,fun _ => post_zero _ _,(Lp.coeFn_zero H 2 P).mono fun _ he _ => he⟩
  | @atom s t i x h =>
    obtain ⟨y,w,hw,hy,he⟩ := post_atom W i x h ha
    refine ⟨_,_,hw,?_,he⟩
    intro j
    by_cases hji : j = i
    · simpa [hji] using hy
    simpa [Pi.single_eq_of_ne hji] using (post_zero (P:=P) q A)
  | sub _ _ ih ik =>
    obtain ⟨d,w,hw,hd,he⟩ := ih
    obtain ⟨e,z,hz,hh,hh'⟩ := ik
    refine ⟨_,_,hw.sub hz,fun i => post_sub (hd i) (hh i),?_⟩
    filter_upwards [he,hh',Lp.coeFn_sub w z] with ω h₁ h₂ he' hω
    rw [he',Pi.sub_apply,h₁ hω,h₂ hω,sub_zero]

variable {σ : Ω → ℝ≥0}

def Live (L : Finset ℚ) (T : ℝ≥0) (σ : Ω → ℝ≥0) (r : ℝ) (ω : Ω) :=
  ∀ j ∈ L, (j:ℝ).toNNReal < T → ((j:ℝ).toNNReal:ℝ) < r → (j:ℝ).toNNReal < σ ω

open Unified.Group16Stop
lemma Simple.keep (h : Simple W c v) (hσ : IsStoppingTime F (liftTime σ))
    (L : Finset ℚ) (T : ℝ≥0) :
    ∃ d w, Simple W d w ∧ (∀ i, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P,
      d i r ω = {ω | Live L T σ r ω}.indicator (c i r) ω) ∧
      ∀ᵐ ω ∂P, T ≤ σ ω → w ω = v ω := by
  classical
  induction L using Finset.induction_on with
  | empty => exact ⟨_,_,h,fun i => ae_of_all _ fun r => ae_of_all _ fun ω =>
      (indicator_of_mem (show Live ∅ T σ r ω by simp [Live]) _).symm,ae_of_all _ fun _ _ => rfl⟩
  | @insert j L _ ih =>
    let q := (j:ℝ).toNNReal
    let A := {ω | σ ω ≤ q ∧ q < T}
    have ma : MeasurableSet[F q] A := by
      have hs : MeasurableSet[F q] {ω | σ ω ≤ q} := by
        have eq : {ω | σ ω ≤ q} = {ω | liftTime σ ω ≤ (q : WithTop ℝ≥0)} := by
          ext ω
          change σ ω ≤ q ↔ (σ ω : WithTop ℝ≥0) ≤ (q : WithTop ℝ≥0)
          exact WithTop.coe_le_coe.symm
        rw [eq]
        exact hσ.measurableSet_le q
      by_cases hq : q < T
      · simpa [A,hq] using hs
      simp [A,hq]
    obtain ⟨d,w,hw,hd,he⟩ := ih
    obtain ⟨e,z,hz,hh,hz'⟩ := hw.post ma
    refine ⟨_,_,hw.sub hz,?_,?_⟩
    · intro i
      filter_upwards [hd i,hh i,Lp.coeFn_sub (d i) (e i)] with r hr h' he'
      rw [Pi.sub_apply,he',Pi.sub_apply]
      filter_upwards [hr,h',Lp.coeFn_sub (d i r) (e i r)] with ω h₁ h₂ h₃
      have eq : Live (insert j L) T σ r ω ↔ Live L T σ r ω ∧ ¬ ((q:ℝ) < r ∧ ω ∈ A) := by
        simp only [Live, Finset.forall_mem_insert,A,mem_ofPred_eq,q]
        grind
      rw [h₃,Pi.sub_apply,h₂]
      simp only [indicator,mem_ofPred_eq,h₁]
      split_ifs <;> grind
    filter_upwards [he,hz',Lp.coeFn_sub w z] with ω hw' he' hz'' hω
    rw [hz'',Pi.sub_apply,hw' hω,he' (fun hA => not_lt_of_ge (hω.trans hA.1) hA.2),sub_zero]
#print axioms Simple.keep
