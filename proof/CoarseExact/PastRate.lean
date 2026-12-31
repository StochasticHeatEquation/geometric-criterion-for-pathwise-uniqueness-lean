import CoarseExact.CappedState
import CoarseExact.ReadJoint
import CoarseExact.PastPrice
import Unified.Local18.DriftAdapted

open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
universe u
set_option maxHeartbeats 1500000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
local instance : PseudoMetrizableSpace (FiniteMeasure ℝ) :=
  SHEUnified.R2B.read_inducing.pseudoMetrizableSpace

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- The true post-jump finite-measure observation clipped to the past,
using a common null set for all time coordinates. -/
theorem value_past_joint (sol : SchemePath D r.scheme γ μ X a)
    (T : ℝ≥0) (n : ℕ) (s : ℝ) :
    ∃ f : ℝ → Ω → ℝ, @Measurable (ℝ × Ω) ℝ
      ((inferInstance : MeasurableSpace ℝ).prod (F (clock ((T:ℝ)+δ) s)))
      inferInstance (Function.uncurry f) ∧
      ∀ᵐ ω ∂P, ∀ v ≥ s, f v ω = stoppedValue K e R δ T X (cut a T n) v ω := by
  let b := (T:ℝ)+δ
  let t := clock b s
  obtain ⟨Y,hy,heY⟩ := capped_state_version (scheme_data sol).adapted (scheme_data sol).cadlag t
  let τ := fun ω => min (cut a T n ω) t
  have hτ : Measurable[F t] τ := min_read (cut_stop (scheme_data sol).predictable T n) t
  let q (z : ℝ × Ω) := min (clock b z.1) (τ z.2)
  let f (v : ℝ) (ω : Ω) := payoff (V K e R (b-q (v,ω))) (Y (q (v,ω)) ω)
  have hq : @Measurable (ℝ × Ω) ℝ≥0
      ((inferInstance : MeasurableSpace ℝ).prod (F t)) inferInstance q := by
    let : MeasurableSpace Ω := F t
    exact ((show Measurable (clock b) by unfold clock; fun_prop).comp measurable_fst).min
      (hτ.comp measurable_snd)
  have hf : @Measurable (ℝ × Ω) ℝ ((inferInstance : MeasurableSpace ℝ).prod (F t))
      inferInstance (Function.uncurry f) :=
    @past_read_joint_simple Ω (F t) Y hy q hq b K e R
  refine ⟨f,hf,?_⟩
  filter_upwards [heY] with ω hw v hv
  have hle : clock b v ≤ t := Real.toNNReal_mono (sub_le_sub_left hv b)
  have he : q (v,ω) = min (clock b v) (cut a T n ω) := by
    dsimp only [q,τ]
    rw [← min_assoc,min_eq_left ((min_le_left ..).trans hle)]
  have he' : min (min (clock b v) (cut a T n ω)) t =
      min (clock b v) (cut a T n ω) :=
    min_eq_left ((min_le_left ..).trans hle)
  dsimp only [f]
  rw [hw,he,he']
  rfl

theorem actual_value_past (sol : SchemePath D r.scheme γ μ X a)
    (T : ℝ≥0) (n : ℕ) (s : ℝ) :
    Measurable[F (clock ((T:ℝ)+δ) s)]
      (stoppedValue K e R δ T X (cut a T n) s) := by
  obtain ⟨f,hf,he⟩ := value_past_joint (K:=K) (e:=e) (R:=R) (δ:=δ) sol T n s
  have hs : Measurable[F (clock ((T:ℝ)+δ) s)] (f s) := hf.comp measurable_prodMk_left
  intro U hU
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hs hU)
  filter_upwards [he] with ω hw
  simp only [mem_preimage,hw s le_rfl]

theorem actual_drift_past (sol : SchemePath D r.scheme γ μ X a)
    (T : ℝ≥0) (n : ℕ) (s : ℝ) :
    Measurable[F (clock ((T:ℝ)+δ) s)]
      (primitive ((T:ℝ)+δ) (stoppedRate r γ K e R δ T X a (cut a T n)) s) := by
  obtain ⟨f,hf,he⟩ := value_past_joint (K:=K) (e:=e) (R:=R) (δ:=δ) sol T n s
  obtain ⟨g,hg,hge⟩ := price_past_joint (r:=r) (γ:=γ) (K:=K) (e:=e) (R:=R)
    (δ:=δ) (scheme_data sol).predictable T n s
  let h := fun ω => ∫ v in Ioc s ((T:ℝ)+δ), f v ω * g v ω
  have hm : Measurable[F (clock ((T:ℝ)+δ) s)] h := by
    let : MeasurableSpace Ω := F (clock ((T:ℝ)+δ) s)
    have ht : Measurable (fun p : ℝ × Ω => f p.1 p.2 * g p.1 p.2) := hf.mul hg
    exact (ht.stronglyMeasurable.integral_prod_left'
      (μ:=(volume : Measure ℝ).restrict (Ioc s ((T:ℝ)+δ)))).measurable
  intro U hU
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hm hU)
  filter_upwards [he] with ω hw
  have hEq : h ω = primitive ((T:ℝ)+δ)
      (stoppedRate r γ K e R δ T X a (cut a T n)) s ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v hv
    change f v ω * g v ω = stoppedRate r γ K e R δ T X a (cut a T n) v ω
    rw [hw v hv.1.le,hge v hv.1.le,rate_price]
  simp only [mem_preimage,hEq]

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.value_past_joint
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.actual_value_past
#print axioms DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop.Tilt.actual_drift_past
