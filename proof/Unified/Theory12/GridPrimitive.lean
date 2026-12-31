import Unified.Theory12.Gate

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

variable [F.IsRightContinuous] [F.IsComplete P]

/-- A single jointly measurable family on the entire real clock. The original
equation is recovered simultaneously on the random interval [0, τ ∧ T]. -/
theorem stopped_grid (rule : GridStopRule W) (hn : 0 < n) (hT : 0 ≤ T)
    (hξ : 0 < ξ) (hg : 0 ≤ γ) (hg' : γ ≤ 1)
    (h : LocalCell W μ T ξ γ X) (ht : IsStoppingTime F τ)
    (hi : MemLp (frame T (stopField τ (cellField X))) 2 (planeNoise P)) :
    ∃ M : ℝ → Ω → sites n → ℝ,
      (∀ j, Measurable (fun p : ℝ × Ω => M p.1 p.2 j)) ∧
      (∀ j s, Reads W (fun ω => M s ω j) (fun z => before s z.1
        (gate T ξ γ (stopField τ (cellField X)) j z))) ∧
      ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) T, (t.toNNReal : WithTop ℝ≥0) ≤ τ ω → ∀ i,
        X t.toNNReal ω i = driftPath (seed n μ) (fun s => X s.toNNReal ω) t i + M t ω i := by
  have hs : IsStoppingTime F (capTime τ T) := ht.min (isStoppingTime_const F _)
  have he (j : sites n) := gate_eq (X := X) (ξ := ξ) (γ := γ) (τ := τ) (P := P) hn hT j
  have hf (j) := (gate_L2 (burn_L2 hξ hg hg' hi) j).ae_eq (he j)
  choose Y hm hy ha using fun j => simultaneous_stop rule (site_pred (local_pred h) j)
    (h.localSquare j) hs (hf j)
  refine ⟨fun t ω j => Y j t.toNNReal ω,fun j => (hm j).comp
    (measurable_fst.real_toNNReal.prodMk measurable_snd),fun j s =>
      window_read _ (hf j) (he j) s (hy j _),?_⟩
  filter_upwards [h.equation,ae_all_iff.mpr ha] with ω hw hw'
  intro t ht' hτ i
  exact (hw t ht' i).trans (congrArg (_ + ·) (hw' i t.toNNReal
    (le_min hτ (WithTop.coe_le_coe.mpr (Real.toNNReal_mono ht'.2)))))

end Unified.Theory12
