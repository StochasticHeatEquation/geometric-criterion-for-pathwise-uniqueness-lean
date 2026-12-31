import Unified.Local18.CutBalance
import Unified.Local18.FlowCadlag
import Unified.TailJumpLocal

/-! Adaptation at the actual physical cut. The exceptional set of
non-càdlàg paths belongs to the past by completeness. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt Unified.Resolve.Occup
variable {p : Parameters} {l : ℝ}

theorem rate_primitive_meas {K : ℝ≥0 → Ω → ℝ} {H : ℝ≥0 × Ω → ℝ}
    (hm : ∀ t, Measurable (K t)) (hc : ∀ ω, IsRightContinuous (fun t => K t ω))
    (hp : Measurable H) (w v : ℝ≥0) :
    Measurable (fun ω => ∫ s in Ioc (w:ℝ) (v:ℝ), K s.toNNReal ω * H (s.toNNReal,ω)) := by
  have mk := BridgeLimit.joint_of_right (I := K) hm hc
  have mx : Measurable (fun z : Ω × ℝ => (z.2.toNNReal,z.1)) :=
    measurable_snd.real_toNNReal.prodMk measurable_fst
  have mj := (mk.comp mx).mul (hp.comp mx)
  exact (mj.stronglyMeasurable.integral_prod_right'
    (ν := volume.restrict (Ioc (w:ℝ) (v:ℝ)))).measurable

variable [F.IsComplete P]

omit [IsProbabilityMeasure P] in
theorem obs_adapted {α : ℝ} (h : RandomPaths P F α (fun _ => μ) X u)
    (j : ℝ) (f : Probe) (r : ℝ) (w v : ℝ≥0) :
    Measurable[F v] (fun ω => ∫ s in Ioc (w:ℝ) (v:ℝ), obsRate X u α j f r s ω) := by
  classical
  let G := {ω | IsCadlag (fun t => X t ω)}
  have mg : MeasurableSet[F v] G := (Filtration.IsComplete.measurableSet_of_null
    (μ := P) (show P Gᶜ = 0 from mem_ae_iff.mp h.cadlag) v).of_compl
  let K (t : ℝ≥0) := G.indicator (fun ω => (f.flow (r-min v t)).test (X (min v t) ω))
  have hm (t) : Measurable[F v] (K t) :=
    (((f.flow _).measurable.comp (h.adapted _)).mono (F.mono (min_le_left ..)) le_rfl).indicator mg
  have hc (ω) : IsRightContinuous (fun t => K t ω) := by
    by_cases hw : ω ∈ G
    · simp only [K,indicator_of_mem hw]
      exact (Tail.cadlag_min (flow_cadlag f r hw) v).isRightContinuous
    simp only [K,indicator_of_notMem hw]
    exact continuous_const.isCadlag.isRightContinuous
  let J (z : Ω × ℝ) := K z.2.toNNReal z.1 * price u α j f r (min z.2.toNNReal v) z.1
  have mv : Measurable[F v] (fun ω => ∫ s in Ioc (w:ℝ) (v:ℝ), J (ω,s)) := by
    exact @rate_primitive_meas Ω (F v) K _ hm hc (price_min h.predictable α j f r v) w v
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) (mv hS)
  filter_upwards [h.cadlag] with ω hw
  have e : (∫ s in Ioc (w:ℝ) (v:ℝ), J (ω,s)) =
      ∫ s in Ioc (w:ℝ) (v:ℝ), obsRate X u α j f r s ω := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro s hs
    have le := Real.toNNReal_le_iff_le_coe.mpr hs.2
    simp only [J,K,indicator_of_mem (show ω ∈ G from hw),min_eq_right le,min_eq_left le,
      Real.coe_toNNReal s (w.coe_nonneg.trans hs.1.le),obsRate]
  simp only [mem_preimage,e]

omit [IsProbabilityMeasure P] in
theorem drift_adapted {α : ℝ} (h : RandomPaths P F α (fun _ => μ) X u)
    (j a b R : ℝ) (n : ℕ) (hl : 0 < l) (s : ℝ≥0) :
    Measurable[F (stepIndex n s)] (testDrift X u α j a b R n hl s) :=
  obs_adapted h j (testWindow a b R n hl) (windowPole n) (startAt n) _

end Unified.Local18
