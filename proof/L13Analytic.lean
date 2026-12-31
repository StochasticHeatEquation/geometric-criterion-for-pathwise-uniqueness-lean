import PhysicalSources27
import L13SameNoise

/- Nested intervals use one Wiener path. Event inclusion first compares
   transition measures for each start; spatial continuity upgrades the
   resulting a.e. kernel order to all positive-time rows. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace OrderChain.Stability Unified.Conv
namespace OrderChain.Analytic
open Unified Unified.Conv Unified.Theory10 Unified.LinearInputs16 Unified.Physical27 SHEUnified.R2
set_option maxHeartbeats 750000

variable {a b c d : ℝ} {T : ℝ≥0} {D E : Domain}

theorem law_mono (ha : a < b) (hc : c < d) (h : Ioo a b ⊆ Ioo c d)
    (hT : 0 < T) (x : ℝ) : law a b T x ≤ law c d T x := by
  rw [law_eq ha hT,law_eq hc hT]
  apply Measure.le_iff.mpr
  intro B hB
  rw [Window.trans_eval _ _ _ hB,Window.trans_eval _ _ _ hB]
  apply measure_mono
  rintro w ⟨hw,hl⟩
  refine ⟨hw,(Window.live_iff _ _ _).mpr ?_⟩
  intro s hs
  exact h ((Window.live_iff _ _ _).mp hl s hs)

lemma kernel_le_ae (ha : a < b) (hc : c < d) (h : Ioo a b ⊆ Ioo c d)
    (hT : 0 < T) (x : ℝ) :
    ∀ᵐ y ∂volume, analyticDirichletKernel a b T x y ≤ analyticDirichletKernel c d T x y := by
  have he := law_mono ha hc h hT x
  rw [law_eq ha hT,law_eq hc hT,← analyticDirichlet_row ha hT,← analyticDirichlet_row hc hT] at he
  have hw : (fun y => ENNReal.ofReal (analyticDirichletKernel a b T x y)) ≤ᵐ[volume]
      (fun y => ENNReal.ofReal (analyticDirichletKernel c d T x y)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      ((analyticDirichlet_meas ha hT x).ennreal_ofReal)
    intro B hB _
    rw [← withDensity_apply _ hB,← withDensity_apply _ hB]
    exact he B
  exact hw.mono fun y hy => (ENNReal.ofReal_le_ofReal_iff
    (analyticDirichlet_nonneg hc hT x y)).mp hy

theorem kernel_le (ha : a < b) (hc : c < d) (h : Ioo a b ⊆ Ioo c d)
    (hT : 0 < T) (x y : ℝ) :
    analyticDirichletKernel a b T x y ≤ analyticDirichletKernel c d T x y := by
  by_cases hx : x ∈ Ioo a b
  · by_cases hy : y ∈ Ioo a b
    · have hl := kernel_le_ae ha hc h hT x
      rw [analyticDirichletKernel,ite_eq_left ⟨hx,hy⟩,analyticDirichletKernel,
        ite_eq_left ⟨h hx,h hy⟩]
      by_contra hn
      let U := {z | dirichletSeries c d T x z < dirichletSeries a b T x z} ∩ Ioo a b
      have hu : IsOpen U := (isOpen_lt (dirichletSeries_continuous hc hT x)
        (dirichletSeries_continuous ha hT x)).inter isOpen_Ioo
      have hz : volume U = 0 := by
        refine measure_mono_null ?_ (ae_iff.mp hl)
        intro z hw he
        rw [analyticDirichletKernel,ite_eq_left ⟨hx,hw.2⟩,analyticDirichletKernel,
          ite_eq_left ⟨h hx,h hw.2⟩] at he
        exact (not_lt_of_ge he) hw.1
      exact (hu.measure_pos volume ⟨y,lt_of_not_ge hn,hy⟩).ne' hz
    rw [analyticDirichletKernel,ite_eq_right (fun k => hy k.2)]
    exact analyticDirichlet_nonneg hc hT _ _
  rw [analyticDirichletKernel,ite_eq_right (fun k => hx k.1)]
  exact analyticDirichlet_nonneg hc hT _ _

lemma nonneg (hD : ValidDomain D) {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    0 ≤ analyticKernel D τ x y := by
  cases D with
  | none => exact heatKernel_nonneg _ _
  | some I =>
    simp only [analyticKernel,ite_eq_left hτ]
    exact analyticDirichlet_nonneg (hD I rfl) (Real.toNNReal_pos.mpr hτ) _ _

theorem monotone (hD : ValidDomain D) (hE : ValidDomain E)
    (h : spatialDomain D ⊆ spatialDomain E) {τ : ℝ} (hτ : 0 < τ) (x y : ℝ) :
    analyticKernel D τ x y ≤ analyticKernel E τ x y := by
  cases E with
  | none => exact (le_abs_self _).trans (analyticKernel_dom D hD hτ _ _)
  | some J =>
    cases D with
    | none =>
      have hn : J.1 ∈ Ioo J.1 J.2 := h (show J.1 ∈ univ from trivial)
      exact (lt_irrefl _ hn.1).elim
    | some I =>
      simp only [analyticKernel,ite_eq_left hτ]
      exact kernel_le (hD I rfl) (hE J rfl) h (Real.toNNReal_pos.mpr hτ) _ _

theorem domination (hD : ValidDomain D) (hE : ValidDomain E)
    (h : spatialDomain D ⊆ spatialDomain E) :
    Spatial.domination (analyticRows D hD) (analyticRows E hE) := by
  intro s t hst x y
  have hp := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
  exact ⟨nonneg hD hp x y,monotone hD hE h hp x y⟩

end OrderChain.Analytic
#check OrderChain.Analytic.domination
#print axioms OrderChain.Analytic.law_mono
#print axioms OrderChain.Analytic.domination
