import L13Join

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


variable {σ : Ω → ℝ≥0}

lemma sample_at (p : Sample R P F s t) (i : Fin R.width) :
    ∀ᵐ z ∂volume, ∀ᵐ ω ∂P, input p i z ω = ∑ j ∈ Finset.range p.N,
      (Ioc (p.time j:ℝ) (p.time (j+1):ℝ)).indicator (fun _ => p.b j i ω) z := by
  filter_upwards [input_evaluate p i] with z hz
  rw [hz]
  apply (Lp.coeFn_fun_finsetSum _ _).trans
  filter_upwards [ae_all_iff.mpr fun j => (p.mem j i).coeFn_toLp,Lp.coeFn_zero H 2 P] with ω hw h₀
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : z ∈ Ioc (p.time j:ℝ) (p.time (j+1):ℝ)
  · rw [indicator_of_mem h,indicator_of_mem h,hw]
  rw [indicator_of_notMem h,indicator_of_notMem h,h₀]
  rfl

lemma gated_at (p : Sample R P F s t) {A : Set Ω} (h : MeasurableSet[F s] A)
    (i : Fin R.width) :
    ∀ᵐ z ∂volume, ∀ᵐ ω ∂P, input (gated p A h) i z ω = A.indicator (input p i z) ω := by
  filter_upwards [sample_at p i,sample_at (gated p A h) i] with z hz hz'
  filter_upwards [hz,hz'] with ω he he'
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω,he,he']
    simp only [gated,indicator_of_mem hω]
  rw [indicator_of_notMem hω,he']
  apply Finset.sum_eq_zero
  intro j _
  simp only [gated,indicator_of_notMem hω,indicator,ite_self,hω,ite_false]

lemma gate_at (p : Sample R P F 0 t) (h : s ≤ t)
    {A : Set Ω} (ha : MeasurableSet[F s] A) (i : Fin R.width) :
    let q := join (firstPart p h) (gated (suffix p h) A ha)
    ∀ᵐ z ∂volume, ∀ᵐ ω ∂P, input q i z ω =
      {ω | (s:ℝ) < z → ω ∈ A}.indicator (input p i z) ω := by
  intro q
  unfold q
  rw [join_input,firstPart_input]
  filter_upwards [gated_at (suffix p h) ha i,
    Lp.coeFn_add (part (Iic (s:ℝ)) measurableSet_Iic (input p i))
      (input (gated (suffix p h) A ha) i),
    part_ae (measurableSet_Iic (a:=(s:ℝ))) (input p i),
    part_ae (measurableSet_Ioi (a:=(s:ℝ))) (input p i)] with z hz h₁ h₂ h₃
  rw [h₁,Pi.add_apply]
  filter_upwards [hz,Lp.coeFn_add (part (Iic (s:ℝ)) measurableSet_Iic (input p i) z)
    (input (gated (suffix p h) A ha) i z),Lp.coeFn_zero H 2 P] with ω hω he h₀
  rw [he,Pi.add_apply,hω,suffix_input,h₂,h₃]
  by_cases hs : (s:ℝ) < z
  · simp only [indicator_of_notMem (show z ∉ Iic (s:ℝ) from hs.not_ge),
      indicator_of_mem (mem_Ioi.mpr hs),h₀,Pi.zero_apply,zero_add]
    simp only [indicator,mem_ofPred_eq]
    split_ifs <;> grind
  rw [indicator_of_mem (mem_Iic.mpr (le_of_not_gt hs)),
    indicator_of_notMem (show z ∉ Ioi (s:ℝ) from hs)]
  simp only [indicator,mem_ofPred_eq,h₀,Pi.zero_apply,ite_self,add_zero]
  split_ifs <;> grind

end AnyRank.Caps
#print axioms AnyRank.Caps.gate_at
