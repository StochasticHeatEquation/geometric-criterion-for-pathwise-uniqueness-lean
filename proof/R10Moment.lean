import R10Formula
import R9Rectangle
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open SHEClosed.Actual SHEClosed.Actual.Tight Unified.Local16 Unified.Local17
namespace DotCM.Fields
open DotCM.Mix Unified.Conv
open scoped Unified.Conv InnerProductSpace RealInnerProductSpace
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {γ : ℝ} {X Y Z : Paths.Process Ω} {u v : Paths.Field Ω}

open G23.JointLaw (MarkedData MarkedLaw)
open Unified.Stable Group17.StableArray
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] Strong.cad_standard
variable {α : Stable.Index} [IsProbabilityMeasure P] (N : MarkedPRM α P F)
    [F.IsComplete P] [F.IsRightContinuous]
    {b : Strong.Fixed α.val} {ρ : Measure MarkedData} {K : Strong.Laws MarkedData}
    [IsMarkovKernel K] {r : Strong.Reader MarkedData} {s h : ℝ≥0} {x c : ℝ} {w : MarkedData → ℝ}
    {L : Set MarkedData} {T : MarkedData → MarkedData} {μ : Strong.State} {hh : 0 < h} {hc : 1 < c}
open DS5.Config (Sample probLaw driver)

open Unified.Gaussian Unified.Mild DotCMCompact.SignedMild
open Zoom.Jump (markUnit mark_unit_pos)

open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped Classical
set_option maxHeartbeats 3600000

theorem marked_source_moment (α : Stable.Index) {b : Strong.Fixed α.val}
    (ha : RootAux.Admissible α.val γ) {q K : ℝ} (hq : 1 < q) (hq' : q < α.val)
    (hK : 0 < K) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) {ε : ℝ} (he : 0 < ε)
    {Y : Paths.Process (Sample α)} {v : Paths.Field (Sample α)}
    (sol : MarkedPath (driver α) b.scheme γ μ Y v)
    (V : Sample α → ℝ) (mv : Measurable[DS5.Config.F α s] V)
    (hi : Integrable V (probLaw α))
    (box : ∀ᵐ z ∂probLaw α, 0 < V z →
      Physical.focus h (Physical.powerIndex α.val γ) x (Y s z) ∈ Local18.box K) :
    let k := Physical.powerIndex α.val γ
    let ξ := (h:ℝ)^(-k) * b.ξ
    (∫⁻ z, (ENNReal.ofReal (sourceSize (driver α) s hh x he V k ξ γ Y z))^q
      ∂probLaw α) < ∞ := by
  intro k ξ
  let D := driver α
  obtain ⟨ρ,hρ,K',hK',r,hr,_⟩ := Strong.marked_regular_input.{0} α b.regular ha
  have path := (Strong.marked_original_map (b:=b) sol hr).2
  obtain ⟨w,mw,ew⟩ := marked_array_weight α s hi mv
  have hs : ∀ᵐ z ∂probLaw α, 0 < w (fullArray D .all z) →
      Physical.focus h k x (Gate.atState r μ s (fullArray D .all z)) ∈ Local18.box K := by
    filter_upwards [path,ew,box] with z hY e m hw
    rw [Gate.atState,hY]
    exact m (by rw [e]; exact hw)
  have hc : 1 < 1+ε := by linarith
  obtain ⟨l,U,hl,hl',heat⟩ := SHEUnified.Group24.Boxed.boxed_heat_means hK
  have inputs := Gate.unedited_mark_band D (b:=b) ha hr (show DS5.Physical.HeatBox K l U from heat)
    hl hl' hq.le hq' μ s hh mw x hc hs
  have hg := (div_pos zero_lt_one (zero_lt_one.trans ha.lower)).trans_le ha.power
  have hp : 0 ≤ ξ := mul_nonneg (Real.rpow_nonneg h.val_nonneg _) b.pos.le
  have mf := Gate.ordinary_meas D (b:=b) ha hr μ mw h k
  let S := Gate.charge D s hh x hc ξ γ mf
  have fin : FiniteCharge (probLaw α) S q :=
    Gate.marked_ready D s hh x hc hp hg ha.sub hq mf
      (Gate.ordinary_nonneg D r μ w h k)
      (Gate.ordinary_clip_pred D (b:=b) ha hr μ s hh x hc mw k) inputs
  refine lt_of_eq_of_lt (lintegral_congr_ae ?_) fin.moment
  filter_upwards [source_formula_at D s hh x he ξ k γ ew path] with z e
  rw [e]
  simp only [S,Gate.charge,Kernel.coe_mk,smul_apply,smul_eq_mul,measure_univ,mul_one]

end DotCM.Fields
#check @DotCM.Fields.marked_source_moment
#print axioms DotCM.Fields.marked_source_moment
