import Unified.Local16.HilbertRate

/-! A finite predictable integral under the tilted law is a Hilbert-valued
square-integrable martingale for the original filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P]
  (c : Control a) {l : ℝ} {u : Paths.Field Ω} (D : MarkedPRM a P F)
  (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
  (hb : ∀ z, |c.field l u z| ≤ 1 / 2)
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {ι : Type*} [Fintype ι]
  [CompleteSpace E]

theorem hilbert_martingale (w : ι → Test a F) (v : ι → E) (T : ℝ≥0) :
    let Q := c.law D hl hu hb T
    let J := fun t ω => ∑ i, (w i).noise D (c.kernel l u) (min t T) ω • v i
    Martingale J F Q ∧ (∀ t, MemLp (J t) 2 Q) ∧ (∀ᵐ ω ∂Q, J 0 ω = 0) := by
  classical
  intro Q J
  let L := fun i r => (w i).noise D (c.kernel l u) (min r T)
  let U := fun i => ContinuousLinearMap.toSpanSingleton ℝ (v i)
  have hm (i) : Martingale (L i) F Q := c.count_martingale D hl hu hb (w i) T
  have hs (i) : Martingale (fun t => U i ∘ L i t) F Q := by
    refine ⟨fun t => (U i).continuous.comp_stronglyMeasurable ((hm i).1 t),?_⟩
    intro s t hst
    exact ((U i).comp_condExp_comm ((hm i).integrable t)).symm.trans
      (EventuallyEq.fun_comp ((hm i).condExp_ae_eq hst) (U i))
  have hsum (S : Finset ι) : Martingale (fun r ω => ∑ i ∈ S, U i (L i r ω)) F Q := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact martingale_zero E F Q
    | @insert i S hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hs i).add ih
  have hz (i) : ∀ᵐ ω ∂Q, L i 0 ω = 0 :=
    (c.count_bracket D hl hu hb (w i) T).2.2.1
  refine ⟨hsum Finset.univ,?_,?_⟩
  · intro t
    exact memLp_finsetSum Finset.univ fun i _ =>
      (U i).comp_memLp' ((c.count_bracket D hl hu hb (w i) T).2.2.2.1 t)
  · filter_upwards [ae_all_iff.mpr hz] with ω hw
    exact Finset.sum_eq_zero fun i _ => by
      change L i 0 ω • v i = 0
      rw [hw,zero_smul]

end Unified.Local16.Control
