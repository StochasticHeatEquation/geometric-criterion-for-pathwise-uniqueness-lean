import PairMoments

/-! Read the original finite white equation in the state convention used
by the cutoff comparison. This also fixes the initial state, including
the zero exterior. All marginal moment assumptions are discharged. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Theory13.DC30
open Unified.Theory12 (sites SiteEquation seed zeroOutside
  given_reads site_nonneg semigroup entry_cont)
open Unified.Theory12.DC30 (site_mean)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {μ : Measure ℝ} [IsFiniteMeasure μ]
    {n : ℕ} {v ξ γ : ℝ} {X J : ℝ≥0 → Ω → sites n → ℝ}

def cells (X : ℝ≥0 → Ω → sites n → ℝ) (t : ℝ) (ω : Ω) : State :=
  zeroOutside (sites n) (X t.toNNReal ω)

theorem white_cell_data (hn : 0 < n) (hv : 0 < v) (hξ : 0 < ξ) (hg : 0 ≤ γ)
    (hg' : γ ≤ 1) (h : SiteEquation W μ v ξ γ X J) :
    Law P (sites n) v (cells X) ∧ Occupied P (sites n) v (cells X) ∧
      (∀ᵐ ω ∂P, cells X 0 ω = zeroOutside (sites n) (seed n μ)) := by
  obtain ⟨M,d,_⟩ := (given_reads hn hv.le hξ hg hg' h).2.2
  have hj : Measurable (Function.uncurry (cells X)) := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i ∈ sites n
    · have hp := (d.pred ⟨i,hi⟩).mono (predictable_le_ambient F) le_rfl
      simp only [Function.uncurry,cells,zeroOutside,dite_eq_left hi]
      exact
        (hp.comp ((measurable_fst.real_toNNReal).prodMk (measurable_snd (α := ℝ) (β := Ω))))
    · simp [Function.uncurry,cells,zeroOutside,hi]
  have hpos := site_nonneg hn hv.le hξ hg hg' h
  have hh : Law P (sites n) v (cells X) := by
    refine ⟨fun t _ => hj.comp (measurable_const.prodMk measurable_id),?_,?_⟩
    · intro t ht
      filter_upwards [hpos] with ω hw i hi
      simpa [cells,zeroOutside,hi] using hw t.toNNReal (Real.toNNReal_mono ht.2) ⟨i,hi⟩
    · intro t _
      filter_upwards with ω
      apply Continuous.continuousWithinAt
      apply continuous_pi
      intro i
      by_cases hi : i ∈ sites n
      · simp only [cells,zeroOutside,dite_eq_left hi]
        exact (h.cont ω ⟨i,hi⟩).comp (show Continuous Real.toNNReal by fun_prop)
      · simp [cells,zeroOutside,hi,continuous_const]
  refine ⟨hh,occupied_of_mean hh hj ?_ ?_,?_⟩
  · intro t ht i hi
    simpa only [cells,zeroOutside,dite_eq_left hi] using (site_mean d ht ⟨i,hi⟩).1
  · intro i hi
    have hc : Continuous (fun t => (semigroup n t *ᵥ seed n μ) ⟨i,hi⟩) := by
      simp only [Matrix.mulVec,dotProduct]
      exact continuous_finsetSum _ fun j _ => (entry_cont _ j).mul continuous_const
    have hi' : IntegrableOn _ (Ioc 0 v) volume := hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    refine Integrable.congr hi' ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    simpa only [cells,zeroOutside,dite_eq_left hi] using
      (site_mean d (t := s) ⟨hs.1.le,hs.2⟩ ⟨i,hi⟩).2.symm
  · have p (j) := Theory12.continuous_pred (h.adapted j) (fun ω => h.cont ω j)
    have l (j) := Theory12.site_local (P := P) (ξ := ξ) hg p h.cont j
    have hz := ae_all_iff.mpr (fun j => localIntegral_unique W _ (l j) (h.integral j)
      (localIntegral_spec W _ (l j)).1)
    filter_upwards [h.equation,hz] with ω hw hω
    have he : X (0:ℝ).toNNReal ω = seed n μ := by
      funext i
      have hu := hw 0 ⟨le_rfl,hv.le⟩ i
      simp only [Real.toNNReal_zero,intervalIntegral.integral_same,add_zero] at hu ⊢
      rw [hω i 0,(localIntegral_spec W _ (l i)).2.1] at hu
      simpa using hu
    exact congrArg (zeroOutside (sites n)) he

end Unified.Theory13.DC30
end
#check Unified.Theory13.DC30.white_cell_data
#print axioms Unified.Theory13.DC30.white_cell_data
