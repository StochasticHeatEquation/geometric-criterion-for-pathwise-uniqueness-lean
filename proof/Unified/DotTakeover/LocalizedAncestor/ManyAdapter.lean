import Unified.DotTakeover.LocalizedAncestor.Original
import MSGAssembly

/-! Optional adapter for the many-samples group. Constants precede the
sequence and only the ordinary errors at this N are consumed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
namespace Unified.DotTakeover.LocalizedAncestor
set_option maxHeartbeats 800000

namespace Many
open Unified.Local16
open Unified.Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}

abbrev liftPair (p : ManyLog.Pair.{w} α γ) : Trial.{w} α γ where
  Ω := p.Ω
  P := p.P
  F := p.F
  d := p.input
  b := p.coef
  μ := p.base
  m := p.m
  hm := p.m_pos
  π₀ := ⟨p.π₀.toMeasure, ⟨by rw [← FiniteMeasure.ennreal_mass,p.π_prob]; simp⟩⟩
  X := p.X
  Y := p.Y
  x := p.x
  y := p.y
  upper := by
    change SchemePath p.input p.coef.scheme γ (p.base + p.m.toNNReal • p.π₀) p.X p.x
    rw [← p.inc_eq]
    exact p.upper
  lower := p.lower

theorem scale_eq (i : ℕ) : scale i = ManyLog.h i := by
  rw [scale,ManyLog.h,one_div,inv_pow]

theorem ball_eq (p : ManyLog.Pair.{w} α γ) (v x r : ℝ) (A : Set p.Ω) :
    (∫ ω, A.indicator (piBall (liftPair p) v.toNNReal x r) ω ∂(liftPair p).Q) =
      ∫ ω, A.indicator (p.piBall v x r) ω ∂p.Q := by
  have ho := Strong.pathwise_order (b:=p.coef) p.lower p.upper
    (by rw [FiniteMeasure.toMeasure_add]; exact Measure.le_add_right le_rfl)
  have ac : p.Q ≪ p.P := withDensity_absolutelyContinuous _ _
  apply integral_congr_ae
  filter_upwards [ho.filter_mono ac.ae_le] with ω le
  by_cases hw : ω ∈ A
  · rw [indicator_of_mem hw,indicator_of_mem hw,piBall,profile_real,Real.ball_eq_Ioo]
    let s := v.toNNReal
    have h : (p.X s ω).toMeasure = (gapState p.X p.Y s ω).toMeasure + (p.Y s ω).toMeasure :=
      (Measure.sub_add_cancel_of_le (le s)).symm
    have e : (gapState p.X p.Y s ω).toMeasure.real univ = p.M s ω := by
      unfold ManyLog.Pair.M massDifference
      rw [← Laplace30.mass_eq,← Laplace30.mass_eq]
      unfold Laplace30.mass
      rw [h,measureReal_add_apply,add_sub_cancel_right]
    exact congrArg (fun a => ManyLog.ball (p.gap v ω) x r / a) e
  rw [indicator_of_notMem hw,indicator_of_notMem hw]

def oldAt (p : ManyLog.Pair.{w} α γ) (L C₃ : ℝ) (N : ℕ) (t y : ℝ) :=
  ∑ i ∈ ManyLog.band N,
    let h := ManyLog.h i
    let A := {ω | ManyLog.heat (p.lowerAt (t-h) ω) h y ≤ C₃*h^powerIndex α γ}
    h^(-ManyLog.exponentA α γ) * ∫ ω, A.indicator (p.piBall (t-h) y (L*Real.sqrt h)) ω ∂p.Q

theorem old_eq (p : ManyLog.Pair.{w} α γ) (L C₃ : ℝ) (N : ℕ) (t y : ℝ) :
    atCenter (liftPair p) L C₃ N t y = oldAt p L C₃ N t y := by
  simp only [atCenter,oldAt,scale_eq]
  apply Finset.sum_congr rfl
  intro i _
  refine congrArg (fun x : ℝ => ManyLog.h i ^ (-ManyLog.exponentA α γ) * x) ?_
  exact ball_eq p (t-ManyLog.h i) y (L*Real.sqrt (ManyLog.h i))
    {ω | ManyLog.heat (p.lowerAt (t-ManyLog.h i) ω) (ManyLog.h i) y ≤
      C₃*ManyLog.h i^powerIndex α γ}

theorem sampled_eq_many (p : ManyLog.Pair.{w} α γ) (H D C₂ : ℝ) (N : ℕ) :
    sampled (liftPair p) H D C₂ N =
      ∑ i ∈ ManyLog.band N, ManySamples.ancestor H D C₂ p i := by
  simp only [sampled,ManySamples.ancestor,ManyLog.Windows.bracket,ManyLog.Windows.slab,scale_eq]
  apply Finset.sum_congr rfl
  intro i _
  let h := ManyLog.h i
  let u := h/D
  refine congrArg (fun x : ℝ => u ^ (-ManyLog.exponentA α γ) * x) ?_
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with x
  exact ball_eq p (t-h) x (Real.sqrt u)
    {ω | ManyLog.heat (p.lowerAt (t-h) ω) ((2*H+4)*u) x ≤ C₂*u^powerIndex α γ}

/-- Fixed-grid, old-center input only. Terms use precisely the many-samples
group's physical pairs, ordinary terminal tests and relative errors. -/
def OldCenterInput (d : ManyLog.Data α γ) (C : ℝ) : Prop :=
  ∃ L C₃ c : ℝ, 0 < L ∧ 0 < C₃ ∧ 0 < c ∧
    ∀ᶠ N : ℕ in atTop, ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ,
      ManyLog.Sampling d p K → ManySamples.Terminals C N p →
      ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ y : ℝ, |y| ≤ 1 →
        ManyLog.Below (fun _ => c*N) (fun n => oldAt (p n) L C₃ N t y)

theorem localized_at {d : ManyLog.Data α γ} {C H D : ℝ}
    (hanc : OldCenterInput.{w} d C) (hH : 32 ≤ H) (hD : 2*(2*H+4) ≤ D) :
    ∃ C₂ c : ℝ, 0 < C₂ ∧ 0 < c ∧ ManySamples.LocalizedAt.{w} d C H D C₂ c := by
  obtain ⟨L,C₃,c,hL,hC,hc,ha⟩ := hanc
  let k := powerIndex α γ
  have dp : 0 < D := by linarith
  have f := factor_pos dp hL k
  refine ⟨threshold D L C₃ k,c/2/factor D L k,threshold_pos dp hC k,by positivity,?_⟩
  filter_upwards [ha,small_indices L] with N hN small p K hs hl
  have h : ∀ t ∈ times, ∀ y : ℝ, |y| ≤ 1 →
      Lower (c*N) (fun n => atCenter (liftPair (p n)) L C₃ N t y) := by
    intro t ht y hy
    obtain ⟨e,he,le⟩ := hN p K hs hl t ht y hy
    simp only [old_eq]
    exact lower_of_error he le
  obtain ⟨e,_,he,b⟩ := localized_at_grid (S:=fun n => liftPair (p n)) hL hc hH hD small h
  exact ⟨e,he,by simpa only [sampled_eq_many] using b⟩

theorem many_input {d : ManyLog.Data α γ} {C : ℝ} (hanc : OldCenterInput.{w} d C) :
    ManySamples.LocalizedAncestorSum.{w} d C := by
  filter_upwards [eventually_ge_atTop (32:ℝ)] with H hH
  obtain ⟨C₂,c,hC,hc,t⟩ := localized_at hanc hH (le_refl (2*(2*H+4)))
  exact ⟨2*(2*H+4),C₂,c,le_rfl,hC,hc,t⟩

end Many
end Unified.DotTakeover.LocalizedAncestor
