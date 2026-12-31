import Unified.Theory10.Gram

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable

section Spans
variable {ι E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] (x : ι → E) (y : ι → H)

def hull := (Submodule.span ℝ (range x)).topologicalClosure

def seed (i : ι) : hull x :=
  ⟨x i,(Submodule.span ℝ (range x)).le_topologicalClosure
    (Submodule.subset_span (mem_range_self i))⟩

theorem dense_seed : DenseRange (Finsupp.linearCombination ℝ (seed x)) := by
  have h : DenseRange (Submodule.inclusion (Submodule.span ℝ (range x)).le_topologicalClosure) :=
    (denseRange_inclusion_iff subset_closure).2 subset_rfl
  intro z
  refine closure_mono ?_ (h z)
  rintro _ ⟨⟨v,hv⟩,rfl⟩
  rw [← Finsupp.range_linearCombination] at hv
  obtain ⟨c,rfl⟩ := hv
  refine ⟨c,Subtype.ext ?_⟩
  change (Finsupp.linearCombination ℝ (seed x) c).val = Finsupp.linearCombination ℝ x c
  simp [Finsupp.linearCombination_apply,Finsupp.sum,seed]

theorem gram_norm (h : ∀ i j, ⟪y i,y j⟫ = ⟪x i,x j⟫) (c : ι →₀ ℝ) :
    ‖Finsupp.linearCombination ℝ y c‖ = ‖Finsupp.linearCombination ℝ (seed x) c‖ := by
  have he (i j : ι) : ⟪y i,y j⟫ = ⟪seed x i,seed x j⟫ := h i j
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq]
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,
    inner_smul_left,inner_smul_right,he]

def fromGram [CompleteSpace H] (h : ∀ i j, ⟪y i,y j⟫ = ⟪x i,x j⟫) :
    hull x →ₗᵢ[ℝ] H :=
  (Finsupp.linearCombination ℝ y).extendOfIsometry (e := Finsupp.linearCombination ℝ (seed x))
    (dense_seed x) (gram_norm x y h)

theorem fromGram_seed [CompleteSpace H] (h : ∀ i j, ⟪y i,y j⟫ = ⟪x i,x j⟫) (i : ι) :
    fromGram x y h (seed x i) = y i := by
  have he : fromGram x y h (Finsupp.linearCombination ℝ (seed x) (Finsupp.single i 1)) =
      Finsupp.linearCombination ℝ y (Finsupp.single i 1) := LinearMap.extendOfIsometry_eq _ _ _ _
  simpa using he

theorem agree_seed (A C : hull x →L[ℝ] H)
    (h : ∀ i, A (seed x i) = C (seed x i)) (v : hull x) : A v = C v := by
  apply (dense_seed x).induction_on (p := fun z => A z = C z) v
    (isClosed_eq A.continuous C.continuous)
  intro c
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,h]

end Spans

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)

def cells (B : Window a) (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (b : Block a F) := (keep B b).fieldClass P

/-- A conditional integral on the full Q-square closure. No P-integrability
is required for its argument. -/
def capIntegral : hull (cells B (capMeasure D B) F) →ₗᵢ[ℝ] Lp ℝ 2 (capMeasure D B) :=
  fromGram _ (fun b => switchOutput D B ((keep B b).incrementClass D)) (retained_gram D B)

theorem capIntegral_seed (b : Block a F) :
    capIntegral D B (seed (cells B (capMeasure D B) F) b) =
      switchOutput D B ((keep B b).incrementClass D) :=
  fromGram_seed _ _ (retained_gram D B) _

def includeOriginal : hull (cells B P F) →L[ℝ] (elementary a P F).topologicalClosure :=
  Submodule.inclusionL (by
    apply Submodule.topologicalClosure_mono
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨b,rfl⟩
    exact ((keep B b).element P).property)

def changeInput : hull (cells B P F) →L[ℝ] hull (cells B (capMeasure D B) F) := by
  let R := hull (cells B (capMeasure D B) F)
  have h : hull (cells B P F) ≤ R.comap (switchInput D B).toLinearMap := by
    refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
      ((Submodule.isClosed_topologicalClosure _).preimage (switchInput D B).continuous)
    rintro _ ⟨b,rfl⟩
    change switchInput D B ((keep B b).fieldClass P) ∈ R
    rw [input_block]
    exact (seed (cells B (capMeasure D B) F) b).property
  exact ((switchInput D B).comp (hull (cells B P F)).subtypeL).codRestrict R
    (fun x => h x.property)

theorem include_seed (b : Block a F) :
    includeOriginal B (seed (cells B P F) b) = (keep B b).inClosure P :=
  Subtype.ext (show (keep B b).fieldClass P = (keep B b).fieldClass P from rfl)

theorem change_seed (b : Block a F) :
    changeInput D B (seed (cells B P F) b) = seed (cells B (capMeasure D B) F) b :=
  Subtype.ext (input_block D B (keep B b))

theorem interchange_seed (b : Block a F) :
    capIntegral D B (changeInput D B (seed (cells B P F) b)) =
      switchOutput D B (D.integralL2 (includeOriginal B (seed (cells B P F) b))) := by
  rw [change_seed,include_seed,capIntegral_seed,MarkedPRM.integralL2_block]

theorem interchange (x : hull (cells B P F)) :
    capIntegral D B (changeInput D B x) =
      switchOutput D B (D.integralL2 (includeOriginal B x)) :=
  agree_seed _ ((capIntegral D B).toContinuousLinearMap.comp (changeInput D B))
    ((switchOutput D B).comp (D.integralL2.toContinuousLinearMap.comp (includeOriginal B)))
    (interchange_seed D B) x

end Unified.Theory10
#print axioms Unified.Theory10.interchange
