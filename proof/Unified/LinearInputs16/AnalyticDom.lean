import Unified.LinearInputs16.AnalyticRows
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
namespace Unified.LinearInputs16
open Unified.Theory10 Unified.Conv SHEUnified.R2
open scoped Unified.Conv

theorem analyticDirichlet_dom {a b : ℝ} (hab : a < b) {d : ℝ} (hd : 0 < d) (y z : ℝ) :
    analyticDirichletKernel a b d.toNNReal y z ≤ heatKernel d (y-z) := by
  have hAE : ∀ᵐ z ∂volume, analyticDirichletKernel a b d.toNNReal y z ≤ heatKernel d (y-z) := by
    filter_upwards [canonical_density_analytic hab hd y] with z hz
    rw [← hz]
    exact (interval a b).density_le canonicalWiener (d,y) z
  by_cases hy : y ∈ Ioo a b
  · by_cases hz : z ∈ Ioo a b
    · rw [analyticDirichletKernel,if_pos ⟨hy,hz⟩]
      by_contra hn
      let g := dirichletSeries a b d.toNNReal y
      let h := fun z => heatKernel d (y-z)
      have hg : Continuous g := dirichletSeries_continuous hab (Real.toNNReal_pos.mpr hd) y
      have hh : Continuous h := by
        unfold h heatKernel
        simp only [if_pos hd]
        fun_prop
      let A := {z | h z < g z} ∩ Ioo a b
      have hA : IsOpen A := (isOpen_lt hh hg).inter isOpen_Ioo
      have hzero : volume A = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hAE)
        intro w hw hle
        have hKw : analyticDirichletKernel a b d.toNNReal y w = g w := if_pos ⟨hy,hw.2⟩
        have hlt : h w < g w := hw.1
        rw [hKw] at hle
        exact (not_lt_of_ge hle) hlt
      exact (ne_of_gt (hA.measure_pos volume ⟨z,lt_of_not_ge hn,hz⟩)) hzero
    · rw [analyticDirichletKernel,if_neg (fun h => hz h.2)]
      exact heatKernel_nonneg _ _
  · rw [analyticDirichletKernel,if_neg (fun h => hy h.1)]
    exact heatKernel_nonneg _ _

theorem analyticKernel_dom (D : Option (ℝ × ℝ)) (hD : ValidDomain D) {d : ℝ} (hd : 0 < d) (y z : ℝ) :
    ‖analyticKernel D d y z‖ ≤ heatKernel d (y-z) := by
  cases D with
  | none =>
    change ‖heatKernel d (y-z)‖ ≤ _
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
  | some I =>
    change ‖if 0 < d then analyticDirichletKernel I.1 I.2 d.toNNReal y z else 0‖ ≤ _
    rw [if_pos hd,Real.norm_of_nonneg (analyticDirichlet_nonneg (hD I rfl) (Real.toNNReal_pos.mpr hd) y z)]
    exact analyticDirichlet_dom (hD I rfl) hd y z

theorem analyticRows_dom (D : Option (ℝ × ℝ)) (hD : ValidDomain D) : Unique.KernelDom (analyticRows D hD) :=
  fun t s hs y z => analyticKernel_dom D hD (sub_pos.mpr (NNReal.coe_lt_coe.mpr hs)) y z

theorem analytic_propTest (D : Option (ℝ × ℝ)) (hD : ValidDomain D) (f : ℝ → ℝ)
    (t s : ℝ≥0) {y : ℝ} (hy : y ∈ spatialDomain D) :
    Unique.propTest (spatialDomain D) (analyticRows D hD) f t s y = stableTest D t f (s,y) := by
  rcases lt_trichotomy s t with h|h|h
  · rw [Unique.propTest,if_neg h.ne,if_pos h,canonical_test_analytic D hD h f y]
    cases D with
    | none => simp [spatialDomain,analyticRows]
    | some I =>
      rw [← integral_indicator (spatialDomain_meas (some I))]
      apply integral_congr_ae
      filter_upwards with z
      by_cases hz : z ∈ spatialDomain (some I)
      · rw [indicator_of_mem hz]
        rfl
      · rw [indicator_of_notMem hz]
        have he : analyticKernel (some I) ((t:ℝ)-s) y z = 0 := by
          unfold analyticKernel
          split_ifs
          · exact if_neg (fun h => hz h.2)
          · rfl
        rw [he,zero_mul]
  · subst s
    rw [Unique.propTest,if_pos rfl,canonical_test_zero,indicator_of_mem hy]
  · rw [Unique.propTest,if_neg h.ne',if_neg h.not_gt]
    cases D with
    | none => simp [stableTest,heatTest,Stable.backwardTest,heatKernel,h.ne',not_lt_of_ge (sub_nonpos.mpr (NNReal.coe_le_coe.mpr h.le))]
    | some I => simp [stableTest,Window.test,h.ne',h.not_gt]

end Unified.LinearInputs16
#print axioms Unified.LinearInputs16.analyticRows_dom
#print axioms Unified.LinearInputs16.analytic_propTest
