import TrialRecovery
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/- Compactness uses only convergence of the two marginals. The price
passes by open-set lower bounds on finite maxima of continuous tests.
No uniform integrability of the two-centre cost is assumed. -/
open MeasureTheory Set Filter TopologicalSpace Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] [PolishSpace X]

theorem convergentTight {a : ℕ → ProbabilityMeasure X} {b : ProbabilityMeasure X}
    (h : Tendsto a atTop (𝓝 b)) :
    IsTightMeasureSet (range (fun n => (a n : Measure X))) := by
  let := upgradeIsCompletelyMetrizable X
  have c : IsCompact (closure (range a)) := h.isCompact_insert_range.closure_of_subset
    (subset_insert _ _)
  apply (isTightMeasureSet_of_isCompact_closure c).subset
  rintro _ ⟨n,rfl⟩
  exact ⟨a n,mem_range_self n,rfl⟩

theorem couplingTight (Q : ℕ → ProbabilityMeasure (X × X)) {L R : ProbabilityMeasure X}
    (l : Tendsto (fun n => (Q n).map Prod.fst) atTop (𝓝 L))
    (r : Tendsto (fun n => (Q n).map Prod.snd) atTop (𝓝 R)) :
    ∃ W : ProbabilityMeasure (X × X), W.map Prod.fst = L ∧ W.map Prod.snd = R ∧
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (Q ∘ φ) atTop (𝓝 W) := by
  have c : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply IsTightMeasureSet.prodMk
    · apply (convergentTight l).subset
      rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · apply (convergentTight r).subset
      rintro _ ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
  obtain ⟨W,_,φ,hs,ht⟩ := c.tendsto_subseq fun n => subset_closure (mem_range_self n)
  exact ⟨W,tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_fst).continuousAt.tendsto.comp ht)
      (l.comp hs.tendsto_atTop),
    tendsto_nhds_unique ((ProbabilityMeasure.continuous_map continuous_snd).continuousAt.tendsto.comp ht)
      (r.comp hs.tendsto_atTop),φ,hs,ht⟩

noncomputable def coordGap (a b : ℕ → ℝ) := ⨆ i, ENNReal.ofReal (a i - b i)

theorem coordMeas : Measurable (fun z : (ℕ → ℝ) × (ℕ → ℝ) => coordGap z.1 z.2) :=
  Measurable.iSup fun i => (((measurable_pi_apply i).comp measurable_fst).sub ((measurable_pi_apply i).comp measurable_snd)).ennreal_ofReal

theorem coordExact {ν ξ : FiniteMeasure ℝ} (a : ν ∈ Shift.regularMeasures)
    (b : ξ ∈ Shift.regularMeasures) :
    coordGap (trial ν) (trial ξ) = ENNReal.ofReal (spliceCost ν ξ) := by
  have h : coordGap (trial ν) (trial ξ) ≤ ENNReal.ofReal (spliceCost ν ξ) :=
    iSup_le fun i => ENNReal.ofReal_le_ofReal (trialCostBound a b i)
  have fin := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h
  refine le_antisymm h ((ENNReal.ofReal_le_iff_le_toReal fin).mpr (costByTrials a b fun i =>
    (ENNReal.ofReal_le_iff_le_toReal fin).mp ?_))
  exact le_iSup (fun j => ENNReal.ofReal (trial ν j - trial ξ j)) i

theorem coordLower {Q : ℕ → ProbabilityMeasure X} {W : ProbabilityMeasure X}
    (h : Tendsto Q atTop (𝓝 W)) {U V : X → ℕ → ℝ} (u : Continuous U) (v : Continuous V)
    {c : ℝ≥0∞} (b : ∀ n, (∫⁻ z, coordGap (U z) (V z) ∂(Q n : Measure X)) ≤ c) :
    (∫⁻ z, coordGap (U z) (V z) ∂(W : Measure X)) ≤ c := by
  let S := fun n : ℕ => Finset.Iic n
  have ns (n : ℕ) : (S n).Nonempty := ⟨n,Finset.mem_Iic.mpr le_rfl⟩
  let f := fun i z => max (U z i - V z i) 0
  let g := fun n z => (S n).sup' (ns n) (fun i => f i z)
  have cg (n) : Continuous (g n) := Continuous.finset_sup'_apply (f:=f) (ns n)
    (fun i _ => (((continuous_apply i).comp u).sub ((continuous_apply i).comp v)).max continuous_const)
  have pg (n) : 0 ≤ g n := fun z =>
    (le_max_right _ _).trans (Finset.le_sup' (fun i => f i z) (Finset.mem_Iic.mpr le_rfl))
  have mono : Monotone (fun n z => ENNReal.ofReal (g n z)) := by
    intro n m h z
    apply ENNReal.ofReal_le_ofReal
    exact Finset.sup'_le _ _ (fun i hi =>
      Finset.le_sup' (fun j => f j z) (Finset.mem_Iic.mpr ((Finset.mem_Iic.mp hi).trans h)))
  have ub (n z) : ENNReal.ofReal (g n z) ≤ coordGap (U z) (V z) := by
    rcases eq_or_ne (coordGap (U z) (V z)) ∞ with e|e
    · rw [e]; exact le_top
    refine (ENNReal.ofReal_le_iff_le_toReal e).mpr (Finset.sup'_le _ _ (fun i _ =>
      max_le ((ENNReal.ofReal_le_iff_le_toReal e).mp (le_iSup (fun j =>
        ENNReal.ofReal (U z j - V z j)) i)) ENNReal.toReal_nonneg))
  have eq (z) : coordGap (U z) (V z) = ⨆ n, ENNReal.ofReal (g n z) := by
    refine le_antisymm (iSup_le fun i => le_iSup_of_le i ?_) (iSup_le fun n => ub n z)
    apply ENNReal.ofReal_le_ofReal
    exact (le_max_left _ _).trans (Finset.le_sup' (fun j => f j z) (Finset.mem_Iic.mpr le_rfl))
  simp_rw [eq]
  rw [lintegral_iSup (fun n => (cg n).measurable.ennreal_ofReal) mono]
  refine iSup_le fun n =>
    (lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
      (μs:=fun i => (Q i : Measure X)) (cg n) (pg n)
      (fun _ ho => ProbabilityMeasure.le_liminf_measure_open_of_tendsto h ho)).trans ?_
  exact (liminf_le_limsup).trans (limsup_le_of_le (h:=Eventually.of_forall fun m =>
    (lintegral_mono (ub n)).trans (b m)))

end CriticalGeometry
