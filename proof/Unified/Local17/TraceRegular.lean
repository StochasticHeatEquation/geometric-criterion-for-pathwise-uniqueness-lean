import Unified.Local17.BandDescent
import Unified.PoissonJump
import Unified.Ucp
/- Replay of the UCP argument and trace definition in 24c8b2aa PositiveJumps. -/

/- One-sided regularity of the actual backward heat martingales. Use a
single pathwise accuracy event from UCP on a compact interval. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  TopologicalSpace
open scoped Topology NNReal ENNReal
namespace Unified.Local17.Bands

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {W : WhiteNoise P F} {D : MarkedPRM a P F} {γ h k : ℝ}
    {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {I : ℝ≥0 → Ω → ℝ} {T : ℝ≥0}

omit [F.IsRightContinuous] in
theorem compensatedNoDown {g : Ω × Point → ℝ}
    (hi : Compensated D g I) (hg : ∀ z, 0 ≤ g z) (T : ℝ≥0) :
    ∀ᵐ w ∂P, noDown T (fun t => I t w) := by
  let A (n : ℕ) (t : ℝ≥0) (w : Ω) := primitive a (D.N w) (fun p => g (w,p)) n t
  obtain ⟨j,_,ha⟩ := ucp_subsequence (P:=P) (T:=T) (f:=A) (g:=I) (hi.isIntegral T)
  filter_upwards [ha,D.finite_on_exhaustion] with w hw hf
  intro t ht c hc
  let e := (c - I t w)/4
  have pe : 0 < e := by unfold e; linarith
  have htend : Tendsto (fun n : ℕ => (1/2:ℝ)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨n,hn,hne⟩ := (hw.and (htend.eventually (gt_mem_nhds pe))).exists
  have hm : Measurable (fun p => g (w,p)) := hi.predictable.measurable.comp measurable_prodMk_left
  have fj : D.N w (exhaustion a (j n)).carrier ≠ ∞ := (hf _).ne
  have jp := primitive_jump fj hm t
  have ge : -(1/2:ℝ)^n < ∫ p in (exhaustion a (j n)).carrier ∩ {p : Point | p.1 = t},
      clipMark (j n) (g (w,p)) ∂D.N w :=
    lt_of_lt_of_le (neg_lt_zero.mpr (by positivity))
      (integral_nonneg fun _ => clipMark_nonneg _ (hg _))
  filter_upwards [jp.eventually (lt_mem_nhds ge),self_mem_nhdsWithin] with s hs hst
  change -(1/2:ℝ)^n < A (j n) t w - A (j n) s w at hs
  have u := (abs_le.mp (hn t ht)).2
  have v := (abs_le.mp (hn s ((show s < t from hst).le.trans ht))).1
  change (1/2:ℝ)^n < (c-I t w)/4 at hne
  linarith

noncomputable def heatTrace (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (μ : FiniteMeasure ℝ) (X : Paths.Process Ω) (h k x : ℝ) (T : ℝ≥0) : Prop :=
  ∃ H : ℝ≥0 → Ω → ℝ, Adapted F H ∧
    (∀ᵐ w ∂P, IsRightContinuous (fun t => H t w) ∧ noDown T (fun t => H t w) ∧
      H 0 w = h^(-k) * HeatStart.evolve μ h x) ∧
    ∀ s ≤ T, H s =ᵐ[P] fun w => h^(-k) * HeatStart.evolve (X s w) (h-s) x

end Unified.Local17.Bands

#check Unified.Local17.Bands.compensatedNoDown
#print axioms Unified.Local17.Bands.compensatedNoDown
#check Unified.Local17.Bands.heatTrace
#print axioms Unified.Local17.Bands.heatTrace
