import WhiteLattice
import RectangularSign

/-! First moments in the actual site coordinates. The semigroup acts on
the same test as in the target lattice inequality. No sign assertion or
dual equation is used. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Theory12.DC30
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {μ ν : Measure ℝ}
    {n : ℕ} {T t ξ γ : ℝ} {X Y : ℝ≥0 → Ω → sites n → ℝ}
    {M N : ℝ → Ω → sites n → ℝ}

theorem read_centered {U : Ω → ℝ} {H : ℝ × Ω × ℝ → ℝ} (h : Reads W U H) :
    (∫ ω, U ω ∂P) = 0 := by
  obtain ⟨x,he,_⟩ := h
  rw [integral_congr_ae he]
  let A := elementarySubspace P F
  let inc := Submodule.inclusion A.le_topologicalClosure
  have hd : DenseRange inc := denseElementary
  obtain ⟨u,hu,hl⟩ := mem_closure_iff_seq_limit.mp (hd x)
  choose e he using hu
  let r (k : ℕ) := representative (e k)
  have hv (k) : closureIntegral W (u k) = (r k).value W := by
    rw [← he, show closureIntegral W (inc (e k)) = _ from closureIntegral_elementary W (e k)]
    rfl
  have hterm := (closureIntegral W).continuous.continuousAt.tendsto.comp hl
  let f : Lp ℝ 2 P → ℝ := fun V => ∫ ω in univ, V ω ∂P
  have hc : Continuous f := by
    have eq : f = fun V => inner ℝ (indicatorConstLp 2 (show MeasurableSet (univ : Set Ω) from MeasurableSet.univ)
        (measure_ne_top P univ) (1 : ℝ)) V :=
      funext fun V => (L2.inner_indicatorConstLp_one _ _ V).symm
    rw [eq]
    exact continuous_const.inner continuous_id
  rw [← setIntegral_univ]
  apply (isClosed_singleton.preimage hc).mem_of_tendsto hterm
  apply Eventually.of_forall
  intro k
  change (∫ ω in univ, closureIntegral W (u k) ω ∂P) = 0
  rw [hv,← (r k).grid.setIntegral_eq_zero_of_le_left (r k).data W
    (s := 0) (fun _ => bot_le) MeasurableSet.univ]
  exact integral_congr_ae (ae_restrict_of_ae ((r k).grid.memLp_integral (r k).data W).coeFn_toLp)

theorem site_mean (h : CellLaw W μ T ξ γ X M) (ht : t ∈ Icc 0 T)
    (i : sites n) :
    Integrable (fun ω => X t.toNNReal ω i) P ∧
      (∫ ω, X t.toNNReal ω i ∂P) = (semigroup n t *ᵥ seed n μ) i := by
  have hr := cell_variation h ht i
  have hi := (reads_moment hr).integrable (by norm_num)
  have he := read_centered hr
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul] at he
  exact ⟨hi,sub_eq_zero.mp he⟩

theorem weighted_mean (hn : 0 < n) (h : CellLaw W μ T ξ γ X M) (ht : t ∈ Icc 0 T)
    (g : sites n → ℝ) :
    Integrable (fun ω => (1/(n:ℝ)) * ∑ i, g i * X t.toNNReal ω i) P ∧
      (∫ ω, (1/(n:ℝ)) * ∑ i, g i * X t.toNNReal ω i ∂P) =
        massPair t (fun i => μ.real (tile n i.val)) g := by
  have hi (i) (_ : i ∈ Finset.univ) := (site_mean h ht i).1.const_mul (g i)
  refine ⟨(integrable_finsetSum _ hi).const_mul _,?_⟩
  rw [integral_const_mul,integral_finsetSum _ hi]
  simp only [integral_const_mul,(fun i => (site_mean h ht i).2),massPair,
    Matrix.mulVec,dotProduct,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [semigroup,transition,transition,prob_symm (sites n) _ j i,seed]
  have hl : 0 < 1/(n:ℝ) := by positivity
  field_simp

theorem diff_mean (hn : 0 < n) [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hx : CellLaw W (μ+ν) T ξ γ X M) (hy : CellLaw W μ T ξ γ Y N)
    (ht : t ∈ Icc 0 T) (g : sites n → ℝ) :
    Integrable (fun ω => meshDiff g (X t.toNNReal ω) (Y t.toNNReal ω)) P ∧
      (∫ ω, meshDiff g (X t.toNNReal ω) (Y t.toNNReal ω) ∂P) =
        massPair t (fun i => ν.real (tile n i.val)) g := by
  obtain ⟨hi,he⟩ := weighted_mean hn hx ht g
  obtain ⟨hj,hf⟩ := weighted_mean hn hy ht g
  simp only [meshDiff,mul_sub,Finset.sum_sub_distrib]
  refine ⟨hi.sub hj,?_⟩
  rw [integral_sub hi hj,he,hf,massPair,massPair,massPair,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [measureReal_def,add_apply,ENNReal.toReal_add (measure_ne_top _ _)
    (measure_ne_top _ _)]
  ring

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.read_centered
#print axioms Unified.Theory12.DC30.read_centered
#check Unified.Theory12.DC30.site_mean
#print axioms Unified.Theory12.DC30.site_mean
#check Unified.Theory12.DC30.weighted_mean
#print axioms Unified.Theory12.DC30.weighted_mean
#check Unified.Theory12.DC30.diff_mean
#print axioms Unified.Theory12.DC30.diff_mean
