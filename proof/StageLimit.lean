import StateLimit

/- The remaining convergence input concerns only the original
one-state marginal. All deterministic cuts and the original driver
classes, including their singular finite starts, are retained. -/
open MeasureTheory Set Filter TopologicalSpace Unified SheTheorem Unified.Stable
  SHEClosed.Actual SHEClosed.Actual.Driven SHEClosed.Joint
open scoped Topology NNReal ENNReal
namespace CriticalGeometry

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {μ : FiniteMeasure ℝ} {b α γ s r k : ℝ} {T : ℝ≥0} {a : Index}

noncomputable def stateAt (P : Measure Ω) [IsProbabilityMeasure P] (X : Paths.Process Ω) (T : ℝ≥0) :
    ProbabilityMeasure (FiniteMeasure ℝ) := ⟨P.map (X T),inferInstance⟩

theorem stateRegular (path : Paths.PathData P F α μ X u) (ht : 0 < T) :
    regularLaw (stateAt P X T) := by
  obtain ⟨v,_,hv⟩ := path.fixed T ht
  exact (ae_map_iff path.adapted.measurable.aemeasurable Shift.measurable_regularMeasures).mpr
    (hv.mono fun w hw => ⟨v w,hw⟩)

theorem sidePositive (μ : FiniteMeasure ℝ) (s k x y : ℝ) : 0 ≤ sidePrice μ s k x y :=
  mul_nonneg (by positivity) (heatMomentNonneg _ _)

theorem scalingPositive (ha : 1 < α) (ha' : α ≤ 2) (hg : γ < 1) : 0 ≤ scaling α γ := by
  have : 0 < α - α*γ := by nlinarith
  exact div_nonneg (by linarith) (by positivity)

variable {Ωn : ℕ → Type*} [mn : ∀ n, MeasurableSpace (Ωn n)] {Pn : ∀ n, Measure (Ωn n)}
    [∀ n, IsProbabilityMeasure (Pn n)] {Fn : ∀ n, Filtration ℝ≥0 (mn n)}
    [∀ n, (Fn n).IsComplete (Pn n)] {δ : Index} {N : ℕ → ℕ}
    (D : ∀ i, MarkedPRM δ (Pn i) (Fn i)) (L : ∀ i, Limit.Layer δ (N i))
    (c : SHEClosed.Conditional.Scheme b) (hn : ∀ i, 0 < N i) (hg : γ ∈ Icc (0:ℝ) 1)

noncomputable def stageLaws (μ : FiniteMeasure ℝ) (T : ℝ≥0) (i : ℕ) :
    ProbabilityMeasure (FiniteMeasure ℝ) :=
  ⟨(Pn i).map (stageState (D i) (L i) μ c (hn i) hg T),inferInstance⟩

theorem stageRegular (ht : 0 < T) (i : ℕ) : regularLaw (stageLaws D L c hn hg μ T i) := by
  have pos : 0 < 1/(N i:ℝ) := by have := hn i; positivity
  exact (ae_map_iff (stageStateMeas (D i) (L i) μ c (hn i) hg T).aemeasurable
    Shift.measurable_regularMeasures).mpr ((sparse_history (D i) (L i)).mono fun w h =>
      snapshotRegular (recipe (L i) c (hn i) hg) μ pos (h T) (NNReal.coe_pos.mpr ht))

theorem stageTransfer {B : ProbabilityMeasure (FiniteMeasure ℝ)}
    (ht : 0 < T) (g : regularLaw B) (lim : Tendsto N atTop atTop)
    (law : stateLimit (stageLaws D L c hn hg μ T) B) (hs : 0 < s) (hr : r ∈ Icc (s/2) s)
    (hsum : r + (T:ℝ) = s) (hk : 0 ≤ k) (x y : ℝ) :
    replacements (B : Measure (FiniteMeasure ℝ)) r k x y
      (sidePrice μ s k x y) (sidePrice μ s k y x) := by
  have hr' : 0 < r := lt_of_lt_of_le (by positivity) hr.1
  refine replacementLimit law g hr' (sidePositive _ _ _ _ _) (sidePositive _ _ _ _ _) ?_
  have h : Tendsto (fun i => 1/(N i:ℝ)) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat.comp lim
  filter_upwards [h.eventually (gt_mem_nhds (show 0 < 127*(T:ℝ) by positivity))] with i hi
  exact ⟨stageRegular D L c hn hg ht i,
    stageReplacements (D i) (L i) μ c (hn i) hg ht hs hr hsum hi.le hk x y⟩

theorem pathTransfer (path : Paths.PathData P F α μ X u) (ht : 0 < T)
    (lim : Tendsto N atTop atTop) (law : stateLimit (stageLaws D L c hn hg μ T) (stateAt P X T))
    (hs : 0 < s) (hr : r ∈ Icc (s/2) s) (hsum : r + (T:ℝ) = s) (hk : 0 ≤ k) (x y : ℝ) :
    replacements (P.map (X T)) r k x y
      (sidePrice μ s k x y) (sidePrice μ s k y x) :=
  stageTransfer D L c hn hg ht (stateRegular path ht) lim law hs hr hsum hk x y

variable [F.IsRightContinuous] [F.IsComplete P]
    {W : WhiteNoise P F} {B : MarkedPRM a P F}

theorem whiteReplacements (sol : Gaussian.Solution W γ μ X u)
    (ht : 0 < T) (lim : Tendsto N atTop atTop)
    (law : stateLimit (stageLaws D (fun i => Limit.atomic δ (hn i))
      (.power : SHEClosed.Conditional.Scheme 2) hn
      ⟨(by norm_num : (0:ℝ) ≤ 1/2).trans sol.admissible.1,sol.admissible.2.le⟩ μ T)
        (stateAt P X T))
    (hs : 0 < s) (hr : r ∈ Icc (s/2) s) (hsum : r + (T:ℝ) = s) (x y : ℝ) :
    replacements (P.map (X T)) r (scaling 2 γ) x y
      (sidePrice μ s (scaling 2 γ) x y) (sidePrice μ s (scaling 2 γ) y x) :=
  pathTransfer D _ _ hn _ sol.paths ht lim law hs hr hsum
    (scalingPositive (by norm_num) le_rfl sol.admissible.2) x y

omit [F.IsRightContinuous] [F.IsComplete P] in
theorem jumpReplacements (sol : LocalSolution B γ μ X u)
    (D : ∀ i, MarkedPRM a (Pn i) (Fn i)) (ht : 0 < T) (lim : Tendsto N atTop atTop)
    (law : stateLimit (stageLaws D (fun i => Limit.truncated a (hn i))
      (.power : SHEClosed.Conditional.Scheme a.val) hn
      ⟨(div_nonneg zero_le_one (zero_lt_one.trans a.property.1).le).trans sol.admissible.1,
        sol.admissible.2.le⟩ μ T) (stateAt P X T))
    (hs : 0 < s) (hr : r ∈ Icc (s/2) s) (hsum : r + (T:ℝ) = s) (x y : ℝ) :
    replacements (P.map (X T)) r (scaling a.val γ) x y
      (sidePrice μ s (scaling a.val γ) x y) (sidePrice μ s (scaling a.val γ) y x) :=
  pathTransfer D _ _ hn _ sol.paths ht lim law hs hr hsum
    (scalingPositive a.property.1 a.property.2.le sol.admissible.2) x y

end CriticalGeometry
