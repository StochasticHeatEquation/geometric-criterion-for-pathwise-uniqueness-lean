import Unified.Theory12.Simultaneous

noncomputable section
open MeasureTheory Filter Topology SheTheorem ProbabilityTheory Set TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m}

variable {n : ℕ} {T ξ γ : ℝ} {μ : Measure ℝ} {X : ℝ≥0 → Ω → sites n → ℝ}
    {W : WhiteNoise P F} {τ : Ω → WithTop ℝ≥0}

def siteSource (ξ γ : ℝ) (X : ℝ≥0 → Ω → sites n → ℝ) (j : sites n)
    (s : ℝ≥0) (ω : Ω) (y : ℝ) :=
  (tile n j.val).indicator (fun _ => Real.sqrt 2 * sigma0 ξ γ (X s ω j) / (1/n)) y

theorem site_pred (h : ∀ i, Measurable[F.predictable] (fun p : ℝ≥0 × Ω => X p.1 p.2 i))
    (j : sites n) : PredictableField F (siteSource ξ γ X j) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField siteSource Set.indicator sigma0
  have hx : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => X p.1.1 p.1.2 j) := (h j).comp measurable_fst
  apply Measurable.ite (measurable_snd (show MeasurableSet (tile n j.val) from
    measurableSet_Ico)) _ measurable_const
  exact (show Measurable (fun r : ℝ => Real.sqrt 2 * ((max 0 r + ξ) ^ γ - ξ ^ γ) / (1/(n:ℝ)))
    by fun_prop).comp hx

theorem field_pred (h : ∀ i, Measurable[F.predictable] (fun p : ℝ≥0 × Ω => X p.1 p.2 i)) (hn : 0 < n) :
    PredictableField F (cellField X) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold PredictableField
  simp only [cellField, ← step_single hn]
  exact Finset.measurable_fun_sum _ fun j _ => by
    unfold Set.indicator
    exact Measurable.ite (measurable_snd (show MeasurableSet (tile n j.val) from
      measurableSet_Ico)) ((h j).comp measurable_fst) measurable_const

theorem one_cell_L2 {f : ℝ≥0 → ℝ} (hc : Continuous f) (j : sites n) (s : ℝ≥0) :
    MemLp (fun p : ℝ × ℝ => (tile n j.val).indicator (fun _ => f p.1.toNNReal) p.2)
      2 (Clock.spaceTime s) := by
  have ht : Continuous (fun r : ℝ => (f r.toNNReal)^2) := by fun_prop
  have hi : IntegrableOn (fun r : ℝ => (f r.toNNReal)^2) (Ioc 0 (s:ℝ)) :=
    ht.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hj : Integrable ((tile n j.val).indicator (fun _ => (1:ℝ))) volume :=
    (integrableOn_const (s := tile n j.val) (by simp [tile])).integrable_indicator measurableSet_Ico
  rw [memLp_two_iff_integrable_sq]
  · refine (Integrable.mul_prod hi hj).congr (ae_of_all _ fun p => ?_)
    simp only [Set.indicator]
    split <;> simp
  · unfold Set.indicator
    exact (Measurable.ite (measurable_snd (show MeasurableSet (tile n j.val) from
      measurableSet_Ico)) (hc.measurable.comp measurable_fst.real_toNNReal)
      measurable_const).aestronglyMeasurable

omit [IsProbabilityMeasure P] in
theorem field_local (h : PredictableField F (cellField X)) (hn : 0 < n)
    (hc : ∀ ω i, Continuous (fun t => X t ω i)) :
    LocallySquareIntegrable P (cellField X) := by
  intro s
  refine ae_of_all _ fun ω => ?_
  have he : MemLp (Couple.Lip.slice (cellField X) ω) 2 (Clock.spaceTime s) := by
    change MemLp (fun p : ℝ × ℝ => stair (X p.1.toNNReal ω) p.2) 2 _
    simp only [← step_single hn]
    exact memLp_finsetSum Finset.univ fun j _ => one_cell_L2 (hc ω j) j s
  have hf := he.eLpNorm_lt_top
  rw [Couple.Lip.norm_energy h] at hf
  intro hh
  rw [hh, ENNReal.top_rpow_of_pos (by norm_num)] at hf
  exact lt_irrefl _ hf

variable [F.IsRightContinuous] [F.IsComplete P]

/-- The given finite equation with the native local Walsh primitive, on one event
for all coordinates and times. No integrability in expectation is required. -/
structure LocalCell (W : WhiteNoise P F) (μ : Measure ℝ) (T ξ γ : ℝ)
    (X : ℝ≥0 → Ω → sites n → ℝ) : Prop where
  adapted : ∀ j, Adapted F (fun t ω => X t ω j)
  cont : ∀ ω j, Continuous (fun t => X t ω j)
  localSquare : ∀ j, LocallySquareIntegrable P (siteSource ξ γ X j)
  equation : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0:ℝ) T, ∀ i,
    X t.toNNReal ω i = driftPath (seed n μ) (fun s => X s.toNNReal ω) t i +
      localIntegral W (site_pred (fun j => continuous_pred (adapted j) (fun w => cont w j)) i)
        (localSquare i) t.toNNReal ω

theorem local_pred (h : LocalCell W μ T ξ γ X) (i : sites n) :
    Measurable[F.predictable] (fun p : ℝ≥0 × Ω => X p.1 p.2 i) :=
  continuous_pred (h.adapted i) (fun ω => h.cont ω i)

end Unified.Theory12
