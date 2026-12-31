import L14Term.Marginals
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified Unified.Local16
open Unified.Local17.Physical
open scoped NNReal ENNReal
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable

noncomputable section
namespace SHEUnified.L14Term

def outer (n : ℕ) := (Ioo (-(n:ℝ)) (n:ℝ))ᶜ
def U (d : ℝ≥0) (n : ℕ) := {μ : FM | μ.mass < (n:ℝ≥0)} ∩
    {μ : FM | μ.toMeasure (outer n) < (d:ℝ≥0∞)}

theorem outer_anti : Antitone outer := by
  intro i j hij
  have h : (i:ℝ) ≤ (j:ℝ) := by exact_mod_cast hij
  exact compl_subset_compl.mpr (Ioo_subset_Ioo (neg_le_neg h) h)

theorem open_U (d : ℝ≥0) (n : ℕ) : IsOpen (U d n) := by
  refine (isOpen_lt FiniteMeasure.continuous_mass continuous_const).inter ?_
  refine isOpen_iff_mem_nhds.mpr fun μ hμ => ?_
  have h := FiniteMeasure.limsup_measure_closed_le_of_tendsto
    (show Tendsto (id : FM → FM) (𝓝 μ) (𝓝 μ) from tendsto_id)
    (show IsClosed (outer n) from isOpen_Ioo.isClosed_compl)
  exact eventually_lt_of_limsup_lt (h.trans_lt hμ)

theorem monotone_U (d : ℝ≥0) : Monotone (U d) := by
  intro i j h μ hμ
  change μ.mass < (i:ℝ≥0) ∧ μ.toMeasure (outer i) < (d:ℝ≥0∞) at hμ
  exact ⟨hμ.1.trans_le (show (i:ℝ≥0) ≤ (j:ℝ≥0) from Nat.cast_le.mpr h),(measure_mono (outer_anti h)).trans_lt hμ.2⟩

theorem outer_empty : ⋂ n, outer n = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨n,hn⟩ := exists_nat_gt |x|
  exact (mem_iInter.mp hx n) (abs_lt.mp hn)

theorem cover_U {d : ℝ≥0} (hd : 0 < d) : ⋃ n, U d n = univ := by
  apply eq_univ_iff_forall.mpr
  intro μ
  obtain ⟨n,hn⟩ := exists_nat_gt μ.mass
  have lim := tendsto_measure_iInter_atTop (μ:=μ.toMeasure)
    (fun n => (show MeasurableSet (outer n) from measurableSet_Ioo.compl).nullMeasurableSet)
    outer_anti ⟨0,measure_ne_top _ _⟩
  rw [outer_empty,measure_empty] at lim
  obtain ⟨k,hk⟩ := (lim.eventually (gt_mem_nhds (show (0:ℝ≥0∞) < d by exact_mod_cast hd))).exists
  exact mem_iUnion.mpr ⟨max n k,hn.trans_le (Nat.cast_le.mpr (le_max_left ..)),
    (measure_mono (outer_anti (le_max_right n k))).trans_lt hk⟩

theorem uniform_U {p : ℕ → ProbabilityMeasure FM} {q : ProbabilityMeasure FM}
    (h : Tendsto p atTop (𝓝 q)) {d : ℝ≥0} (hd : 0 < d) (ε : ℝ≥0∞)
    (hp : 0 < ε) (he : ε ≤ 1) :
    ∃ k : ℕ, ∀ n, (p n).toMeasure (U d k)ᶜ ≤ ε := by
  letI := TopologicalSpace.metrizableSpaceMetric FM
  have hc : IsCompact (closure (range p)) :=
    h.isCompact_insert_range.of_isClosed_subset isClosed_closure
      (closure_minimal (subset_insert ..) h.isCompact_insert_range.isClosed)
  obtain ⟨k,hk⟩ := exists_measure_iUnion_gt_of_isCompact_closure
    (U d) (open_U d) (cover_U hd) hc ε hp he
  refine ⟨k, fun n => ?_⟩
  have ho := hk (p n) (mem_range_self n)
  rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure] at ho
  rw [measure_compl (open_U d k).measurableSet (measure_ne_top _ _),measure_univ,
    tsub_le_iff_tsub_le]
  exact ho.le.trans (measure_mono (iUnion_subset fun i => iUnion_subset fun hi =>
    monotone_U d hi))

end SHEUnified.L14Term
end
#print axioms SHEUnified.L14Term.uniform_U
