import Actual.StripOrder
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight.Series
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace Driven
variable {I : Type} [Countable I]

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] [IsProbabilityMeasure P]

theorem order_closed_law {X : ∀ n, Ωn n → Space × Space} {Y : Ω → Space × Space}
    (law : TendstoInDistribution X atTop Y Pn P)
    (h : ∀ n, ∀ᵐ ω ∂Pn n, Dominated (X n ω).1 (X n ω).2) :
    ∀ᵐ ω ∂P, Dominated (Y ω).1 (Y ω).2 := by
  let S := {p : Space × Space | Dominated p.1 p.2}
  have ha (n : ℕ) : Pn n (X n ⁻¹' S) = 1 := by
    have he := (ae_map_iff (law.forall_aemeasurable n) dominated_closed.measurableSet).mpr (h n)
    have hu : (Pn n).map (X n) Sᶜ = 0 := ae_iff.mp he
    rw [← Measure.map_apply_of_aemeasurable (law.forall_aemeasurable n) dominated_closed.measurableSet]
    exact (prob_compl_eq_zero_iff dominated_closed.measurableSet).mp hu
  have hb : 1 ≤ P (Y ⁻¹' S) := by
    apply le_trans _ (closed_limsup law dominated_closed)
    change 1 ≤ limsup (fun n => Pn n (X n ⁻¹' S)) atTop
    simp only [ha,limsup_const,le_refl]
  rw [← Measure.map_apply_of_aemeasurable law.aemeasurable_limit dominated_closed.measurableSet] at hb
  apply (ae_map_iff law.aemeasurable_limit dominated_closed.measurableSet).mp
  apply ae_iff.mpr
  exact (prob_compl_eq_zero_iff dominated_closed.measurableSet).mpr (le_antisymm (prob_le_one) hb)

variable {Fn : ∀ n, Filtration ℝ≥0 (mn n)} [∀ n, (Fn n).IsComplete (Pn n)]
    {j : ℕ → ℕ} (D : ∀ n, MarkedPRM δ (Pn n) (Fn n)) (L : ∀ n, Layer δ (j n))
    (M : I → FiniteMeasure ℝ) (b : Scheme a) (hp : ∀ n, 0 < j n) (hg : γ ∈ Icc (0:ℝ) 1)
    {Y : Ω → Bundle I}

theorem series_order (law : TendstoInDistribution
    (fun n => pack (D n) (L n) M b (hp n) hg) atTop Y Pn P) :
    ∀ᵐ ω ∂P, ∀ i j, (M i).toMeasure ≤ (M j).toMeasure → Dominated ((Y ω).1 i) ((Y ω).1 j) := by
  apply ae_all_iff.mpr
  intro i
  apply ae_all_iff.mpr
  intro j
  by_cases h : (M i).toMeasure ≤ (M j).toMeasure
  · have hc : Continuous (fun z : Bundle I => (z.1 i,z.1 j)) :=
      (coord_cont i).fst.prodMk (coord_cont j).fst
    exact (order_closed_law (law.continuous_comp hc)
      (fun n => stage_order (D n) (L n) b (hp n) hg h)).mono fun _ ho _ => ho
  exact ae_of_all _ fun _ he => (h he).elim

end SHEClosed.Actual.Tight.Series
