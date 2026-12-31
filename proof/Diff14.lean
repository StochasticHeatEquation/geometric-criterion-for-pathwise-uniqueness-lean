import Slice13
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

open Real
variable (P : Gen.Par) (ha : 0 < a) (A : Suite)
    {ρ : ℝ × Ω → ℝ → ℝ} {z : ℝ × Ω} {h x : ℝ}

def Good (D : PathData Ω) (ρ : ℝ × Ω → ℝ → ℝ) (z : ℝ × Ω) : Prop :=
   D.m z = ac (ρ z) ∧ Integrable (ρ z)

theorem pos_q (hz : Good D ρ z) (ne : D.m z ≠ 0) (hh : 0 < h) (x : ℝ) :
    0 < P.q1 (ρ z) x h := by
  haveI : IsFiniteMeasure (ac (ρ z)) := isFiniteMeasure_withDensity_ofReal hz.2.hasFiniteIntegral
  have e : Function.support (P.weight h x) = univ :=
    Set.eq_univ_of_forall (fun y => (P.wp hh x y).ne')
  rw [q1,integral_pos_iff_support_of_nonneg (fun y => (P.wp hh x y).le)
    (P.weight_int hh _ x),e,← hz.1]
  exact Measure.measure_univ_pos.mpr ne

theorem obs_q (hz : Good D ρ z) (x r : ℝ) :
    ((win P D ha).now (z,x,r)).z = P.q1 (ρ z) x (posH a r) := by
  change (∫ y, P.weight _ _ y ∂D.m z) = _
  rw [hz.1]
  rfl

theorem scale_at (hz : Good D ρ z) (hh : 0 < h) (x : ℝ) :
    HasDerivAt (fun r => valPsi P D ha A (z,x,r)) (hPsi P D ha A ρ (z,x,h)) h := by
  by_cases ne : D.m z = 0
  · have null (r : ℝ) : ((win P D ha).now (z,x,r)).z = 0 := by
      change (∫ y, P.weight (posH a r) x y ∂D.m z) = 0
      simp [ne]
    simp only [valPsi,hPsi,null,(P.zero A _).1,ite_true]
    exact hasDerivAt_const _ _
  have hp := pos_q P hz ne hh x
  have d := P.differentiate hh hz.2 x
  have he : (fun r => valPsi P D ha A (z,x,r)) =ᶠ[𝓝 h] P.Psi A (ρ z) x := by
    filter_upwards [Ioi_mem_nhds hh] with r hr
    have hr' : 0 < r := hr
    change P.psi A (P.stateAt (D.m z) (posH a r) x (posH_pos ha r)).z
      (P.stateAt (D.m z) (posH a r) x (posH_pos ha r)).n = _
    rw [hz.1,P.state_ac _ _ _ _ (pos_q P hz ne (posH_pos ha r) x)]
    change P.Psi A (ρ z) x (posH a r) = _
    rw [show posH a r = r from if_pos hr']
  have hc : P.Psi A (ρ z) x =ᶠ[𝓝 h]
      fun r => P.coord A (P.q1 (ρ z) x r) (P.q2 (ρ z) x r) (P.q3 (ρ z) x r) := by
    filter_upwards [Ioi_mem_nhds hh] with r hr
    exact P.psi_coord A hr (pos_q P hz ne hr x)
  have hd := (P.path A d.heat1 d.heat2 d.heat3 hp).congr_of_eventuallyEq hc
  rw [hPsi,obs_q P ha hz,show posH a h = h from if_pos hh,ite_eq_right hp.ne']
  change HasDerivAt _ (deriv _ (posH a h)) _
  rw [show posH a h = h from if_pos hh]
  exact hd.differentiableAt.hasDerivAt.congr_of_eventuallyEq he
