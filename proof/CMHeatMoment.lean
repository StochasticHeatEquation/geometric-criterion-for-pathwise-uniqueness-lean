import CMScaledHeat
import CMReadPeak
import Unified.Local17.TimeChange

/-! Real conditional moment of one physical backward heat loss. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
open Unified.Local16 ShortV8 ClockRoot Strong
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α γ q k x d : ℝ} {s δ : ℝ≥0}

def gridPath (X : Paths.Process Ω) (l : ℝ≥0) (k x : ℝ) : Paths.Process Ω :=
  fun t ω => Local17.Physical.focus (l:ℝ) k x (X (l*t) ω)

def scaledScheme (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    [F.IsComplete P] [F.IsRightContinuous] (X : Paths.Process Ω) (α γ k x : ℝ) (l : ℝ≥0) : Prop :=
  ∃ (hl : 0 < l) (L : Driver P (Local17.Zoom.changed F hl) α)
    (b : Fixed α) (ν : State) (u : Paths.Field Ω),
      SchemePath L b.scheme γ ν (gridPath X l k x) u

theorem probe_meas {l t : ℝ} (hl : 0 < l) (ht : 0 ≤ t) (k x : ℝ) :
    Measurable (probe x k l t) := by
  have h0 : 0 < 127*l+t := by positivity
  let g := fun y => heatKernel (127*l+t) (x-y)
  have hg : Continuous g := (continuous_heatKernel h0).comp (continuous_const.sub continuous_id)
  have hb (y : ℝ) : ‖g y‖ ≤ heatKernel (127*l+t) 0 := by
    rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
    exact heatKernel_le_at_zero h0 _
  have hm : Continuous (fun μ => HeatStart.evolve μ (127*l+t) x) :=
    FiniteMeasure.continuous_integral
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg _ hb)
  exact hm.measurable.div_const _

set_option maxHeartbeats 1500000 in
theorem one_heat [F.IsComplete P] [F.IsRightContinuous] {X : Paths.Process Ω}
    (mx : ∀ t, Measurable (X t)) (ha : RootAux.Admissible α γ) (hj : α*γ < q)
    (hqa : q < α) (s l δ : ℝ≥0) (hδ : 0 < δ) (hu : δ ≤ 1)
    (H : scaledScheme P F X α γ k x l) :
    let g := fun ω => relativeHeat x k l ((l:ℝ)*δ) (X s ω) (X (s+l*δ) ω) ^ q
    Integrable g P ∧ ∀ᵐ ω ∂P, P[g | F s] ω ≤
      ((constant α γ q) * (δ:ℝ≥0∞)^((1-α*γ/2)/α)).toReal ^ q := by
  obtain ⟨hl,L,b,ν,u,h⟩ := H
  let r := s/l
  have er : l*r=s := mul_div_cancel₀ _ hl.ne'
  have et : l*(r+δ)=s+l*δ := by rw [mul_add,er]
  have hF : Local17.Zoom.changed F hl r = F s := by change F (l*r) = _; rw [er]
  have hd : (δ:ℝ) ≤ 1 := by exact_mod_cast hu
  obtain ⟨hk,_,hc⟩ := short_backward_heat (L:=L) (b:=b) h hδ hu
    (D:=127+(δ:ℝ)) (by linarith) (by linarith) 0 hj hqa
  have hc' := hc r
  rw [hF] at hc'
  have ht : 0 ≤ (1-α*γ/2)/α := by
    have hle : α*γ ≤ 2 := by rw [mul_comm]; exact ha.high
    exact div_nonneg (by linarith) (zero_lt_one.trans ha.lower).le
  have hl' : 0 < (l:ℝ) := NNReal.coe_pos.mpr hl
  have hq := q_pos ha hj
  refine read_peak_bound (F:=F) (s:=s)
    (ENNReal.mul_ne_top hk (ENNReal.rpow_ne_top_of_nonneg ht ENNReal.coe_ne_top))
    hq ?_ ?_ ?_ hc'
  · have m1 := (probe_meas (t:=(l:ℝ)*δ) hl' (by positivity) k x).comp (mx s)
    have m2 := (probe_meas hl' (le_refl 0) k x).comp (mx (s+l*δ))
    exact ((continuous_abs.measurable.comp (m2.sub m1)).div (m1.const_add 1)).pow_const q
  · intro ω
    have h0 : 0 ≤ probe x k l ((l:ℝ)*δ) (X s ω) :=
      div_nonneg (HeatStart.nonneg _ _ _) (by positivity)
    unfold relativeHeat
    dsimp only
    positivity
  · intro ω
    unfold restarted gridPath
    rw [er]
    exact loss_under_peak hl' hq hδ rfl _ _ _ (by rw [et])

end DotCM.Mix
#check @DotCM.Mix.probe_meas
#print axioms DotCM.Mix.probe_meas
#check @DotCM.Mix.one_heat
#print axioms DotCM.Mix.one_heat
