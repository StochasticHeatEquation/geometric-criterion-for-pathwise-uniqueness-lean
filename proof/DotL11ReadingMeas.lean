import DotL11CommonStopped

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 380000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}


namespace Tilt
open Unified.Gaussian
variable {φ ψ : Mild.Family} {C : ℝ} {t : ℝ≥0} {s : ℝ}
    {f q : ℕ → Shape} {G : Mild.Test → Ω → ℝ} {I : ℝ≥0 → Ω → ℝ}

open TopologicalSpace

omit [IsProbabilityMeasure P] in
/-- A right continuous reading needs no joint measurability assumption.
Approximations use countably many measurable versions at clipped fixed times. -/
theorem Reading.at_measurable (h : Reading P G T φ I)
    (hm : ∀ z ≤ T, AEMeasurable (I z) P)
    {τ : Ω → ℝ≥0} (mt : Measurable τ) (ht : ∀ ω, τ ω ≤ T) :
    AEStronglyMeasurable (fun ω => I (τ ω) ω) P := by
  classical
  let d := denseSeq ℝ≥0
  let p (k n : ℕ) (ω : Ω) := d n ∈ Ioo (τ ω) (τ ω + 1 / ((k:ℝ≥0)+1))
  have hex (k : ℕ) (ω : Ω) : ∃ n, p k n ω :=
    (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_add_of_pos_right _ (by positivity)))
  let V (n : ℕ) := (hm (min (d n) T) (min_le_right ..)).mk _
  let q (k : ℕ) (ω : Ω) := d (Nat.find (hex k ω))
  have hq (k : ℕ) (ω : Ω) : q k ω ∈ Ioo (τ ω) (τ ω + 1 / ((k:ℝ≥0)+1)) :=
    Nat.find_spec (hex k ω)
  have hm' (k : ℕ) : Measurable (fun ω => V (Nat.find (hex k ω)) ω) := by
    apply Measurable.find (f := V) (p := p k)
      (fun n => (hm (min (d n) T) (min_le_right ..)).measurable_mk) _ (hex k)
    intro n
    exact (measurableSet_lt mt measurable_const).inter
      (measurableSet_lt measurable_const (mt.add measurable_const))
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (fun n => (hm' n).aestronglyMeasurable) ?_
  filter_upwards [h.right,ae_all_iff.mpr
    (fun n => (hm (min (d n) T) (min_le_right ..)).ae_eq_mk)] with ω hc he
  have hlim : Tendsto (fun k => q k ω) atTop (𝓝 (τ ω)) := by
    have hl : Tendsto (fun k : ℕ => τ ω + 1/((k:ℝ≥0)+1)) atTop (𝓝 (τ ω)) := by
      simpa using (tendsto_const_nhds (x:=τ ω)).add tendsto_one_div_add_atTop_nhds_zero_nat
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
      (fun k => (hq k ω).1.le) (fun k => (hq k ω).2.le)
  rcases (ht ω).eq_or_lt with e|e
  · refine tendsto_const_nhds.congr' (Eventually.of_forall fun k => ?_)
    have hu : T ≤ q k ω := e ▸ (hq k ω).1.le
    exact (congrArg (fun z => I z ω) (e.trans (min_eq_right hu).symm)).trans
      (he (Nat.find (hex k ω)))
  have hr := (hc _ e).tendsto.comp (tendsto_nhdsWithin_iff.mpr
    ⟨hlim,Eventually.of_forall fun k => (hq k ω).1⟩)
  apply hr.congr'
  filter_upwards [hlim.eventually (gt_mem_nhds e)] with k hk
  have hu : q k ω ≤ T := (show q k ω < T from hk).le
  exact (congrArg (fun z => I z ω) (min_eq_left hu).symm).trans
    (he (Nat.find (hex k ω)))

omit [F.IsRightContinuous] in
theorem space_meas (hp : Paths.PredictableField F.predictable a)
    {Q : Shape} (hQ : Measurable (Function.uncurry Q)) (b : ℝ) (t : ℝ≥0) :
    Measurable (fun ω => ∫ v in Ioc (0:ℝ) t, spaceRate Q b a ω v) := by
  have ha := Measurable.mono hp (MeasurableSpace.prod_mono
    (SheTheorem.predictable_le_ambient F) le_rfl) le_rfl
  have hm : Measurable (fun p : (Ω × ℝ) × ℝ =>
      (a p.1.2.toNNReal p.1.1 p.2 : ℝ) * Q (b-p.1.2) p.2) :=
    (measurable_coe_nnreal_real.comp (ha.comp
      ((measurable_fst.snd.real_toNNReal.prodMk measurable_fst.fst).prodMk measurable_snd))).mul
      (hQ.comp ((measurable_const.sub measurable_fst.snd).prodMk measurable_snd))
  exact ((hm.stronglyMeasurable.integral_prod_right' (ν:=volume)).integral_prod_right'
    (ν:=volume.restrict (Ioc (0:ℝ) (t:ℝ)))).measurable

end Tilt
end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
