import Unified.VisitPair.SamplingRateV8
import Unified.VisitPair.RescalePair

/-! biased-first-sampling-visit-proof, V8.

The ordinary hypothesis is the first estimate alone with its stated
uniform rate.  The proof uses the actual deterministic restart theorem and
the simultaneous transformation of both weak equations.  No second visit,
short-product bound or choice of a new regularization sequence is needed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology

namespace Unified.VisitPair.FirstSampling
open Local16 Local18.Focus
open Local17.Physical (powerIndex)
open ManyLog (unitTime)
universe w
variable {α γ h u H C₂ c C e D : ℝ}

/-- The actual ordinary observation in the specified units, with both
paths pushed by the same spatial, temporal and driver transformation. -/
theorem normalize (p : ManyLog.Pair.{w} α γ) (hu : 0 < u) (he : 0 ≤ e)
    (estimate : FirstAt.{w} p.coef γ u H C₂ c C e) :
    OrdinaryInUnits p.input p.coef γ u (powerIndex α γ) H C₂ C c e := by
  intro x hx μ ν hμ hs hz X Y v v' hX hY
  let k := powerIndex α γ
  let hT := Real.toNNReal_pos.mpr hu
  rcases (show 0 ≤ total (focus u k x ν) from measureReal_nonneg).eq_or_lt with h|_
  · exact ordinary_zero (b:=p.coef) hX hY hu h.symm he H C c
  obtain ⟨hξ,hA,upper,lower⟩ := Dilation.pair (d:=p.input) (b:=p.coef) hu x hX hY
  let b := Dilation.params p.coef hT k x
  have a := pair_of_paths (b:=b) upper lower
  let q : ManyLog.Ordinary.{w} α γ :=
    { Ω := p.Ω, P := p.P, F := Local17.Zoom.changed p.F hT,
      input := Dilation.driver p.input hT x, coef := b,
      base := focus u k x μ, inc := focus u k x ν,
      X := scaledPath u k x X, Y := scaledPath u k x Y,
      x := Local17.Zoom.field u.toNNReal k x v,
      y := Local17.Zoom.field u.toNNReal k x v',
      upper := upper, lower := lower, order := a.ord.mono fun _ h s _ => h s }
  have bound := estimate x (abs_le.mpr hx) q hξ hA hμ hs hz
  have mf : MeasurableSet (firstEvent q.X q.Y H C c) :=
    (measurableSet_le ((meas_heat H 0).comp ((a.ay 1).mono (q.F.le _) le_rfl))
      measurable_const).inter (measurableSet_le measurable_const
        ((meas_mass unit_meas).comp ((a.ax 1).mono (q.F.le _) le_rfl)))
  refine bound.trans_eq ?_
  rw [firstObs, ← integral_indicator mf]
  apply integral_congr_ae
  filter_upwards with ω
  simp only [firstEvent, Set.indicator, mem_ofPred_eq, Z, q, scaledPath,
    mul_one, income, k]

/-- Quantitative bound for the unmodified sampling pair and its actual Q. -/
theorem single (p : ManyLog.Pair.{w} α γ) (hu : 0 < u) (uh : u ≤ h) (hh : h ≤ 1)
    (hH : 32 ≤ H) (hc : 0 < c) (he : 0 ≤ e)
    (estimate : FirstAt.{w} p.coef γ u H C₂ c C e) :
    c * ancestor p h u H C₂ - cost p u c e ≤ observed p h u H (c/2) C := by
  apply use_grid
  have hz : 0 < total p.inc := by rw [initial_increment]; exact p.m_pos
  exact actual_grid (d:=p.input) (b:=p.coef) p.upper p.lower hz hu uh hh
    (by linarith) hc he (normalize p hu he estimate)

/-- The extended supremum equals the exceedance event, path by path. -/
theorem maximal_iff (p : ℕ → ManyLog.Pair.{w} α γ) :
    ManyLog.MaxSmall p ↔ ∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (p n).Q.real {ω | (δ : EReal) <
        ⨆ s : Iic (2:ℝ≥0), ((p n).M s.val ω : EReal)}) atTop (𝓝 0) := by
  have eq (n : ℕ) (δ : ℝ) :
      {ω | ∃ s ≤ (2:ℝ≥0), δ < (p n).M s ω} =
      {ω | (δ : EReal) < ⨆ s : Iic (2:ℝ≥0), ((p n).M s.val ω : EReal)} :=
    exceed_eq_sup (p n).X (p n).Y δ
  unfold ManyLog.MaxSmall
  simp only [eq]

/-- At a fixed grid, the two maximal tails are at strictly positive,
n-independent levels. The normalized error uses only the original m. -/
theorem at_grid (p : ℕ → ManyLog.Pair.{w} α γ) (hD : 1 ≤ D)
    (hH : 32 ≤ H) (hc : 0 < c) (tail : ManyLog.MaxSmall p) (i : ℕ)
    (ord : FirstRate p (unitTime D i) H C₂ c C) :
    Tendsto (fun n => deficit (p n) D H C₂ (c/2) c C i) atTop (𝓝 0) := by
  have hu := ManyLog.unitTime_pos (zero_lt_one.trans_le hD) i
  have hh : ManyLog.h i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have uh : unitTime D i ≤ ManyLog.h i := div_le_self (by unfold ManyLog.h; positivity) hD
  obtain ⟨ε,he,rate,ord⟩ := ord
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (cost_tendsto hu hc rate tail)
    (Eventually.of_forall fun n => le_max_left _ _) ?_
  filter_upwards [ord] with n hn
  exact max_le (cost_nonneg (p n) hu hc (he n))
    (sub_le_comm.mp (single (p n) hu uh hh hH hc (he n) hn))

/-- Original V8 biased first sampling visit.  Choose c₀, c' and C₀ once,
even before the grid, the sampling sequence and the observation rectangle.
For every fixed finite family there is one nonnegative error sequence.
Taking a singleton gives the stated estimate at each fixed grid. -/
theorem biased_first_sampling_visit_v8 (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (α γ C₂ : ℝ) :
    ∃ c₀ c' C₀ : ℝ, 0 < c₀ ∧ 0 < c' ∧ 0 < C₀ ∧
      c₀ = c/2 ∧ c' = c ∧ C₀ = C ∧
      ∀ D : ℝ, 1 ≤ D → ∀ p : ℕ → ManyLog.Pair.{w} α γ,
      (∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
        (p n).Q.real {ω | (δ : EReal) <
          ⨆ s : Iic (2:ℝ≥0), ((p n).M s.val ω : EReal)}) atTop (𝓝 0)) →
      ∀ I : Finset ℕ, (∀ i ∈ I, FirstRate p (unitTime D i) H C₂ c C) →
        ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n, ∀ i ∈ I, c' * ancestor (p n) (ManyLog.h i) (unitTime D i) H C₂ - r n ≤
            observed (p n) (ManyLog.h i) (unitTime D i) H c₀ C₀ := by
  refine ⟨c/2, c, C, half_pos hc, hc, hC, rfl, rfl, rfl, ?_⟩
  intro D hD p tail I ord
  exact finite_grids I fun i hi => at_grid p hD hH hc ((maximal_iff p).mpr tail) i (ord i hi)

end Unified.VisitPair.FirstSampling
