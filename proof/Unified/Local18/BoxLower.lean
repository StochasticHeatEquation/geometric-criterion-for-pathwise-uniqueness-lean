import Unified.Local18.BoxZoom
import Unified.Local18.Vacant
import Unified.Local18.TargetAccess

/-! The one-site part of zoom-boundary-hits. Work in zoom coordinates
until the last step. The delay depends only on the analytic constants. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Unified.Shift
open scoped NNReal ENNReal

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ

def delays := Ioo (0:ℝ) (1/16)

structure ZoomInputs (K : ℝ≥0 → Kernel FM FM) (F : ℝ → FM → FM) : Prop where
  cross : crossingRule
  event : MeasurableSet unitEvent
  meas : ∀ b ∈ delays, Measurable (F b)
  profile : ∀ b ∈ delays, profileScale (F b) b
  law : ∀ b ∈ delays, ∀ η, (K b.toNNReal η).map (F b) = K 1 (F b η)

def zoomAccess (K : ℝ≥0 → Kernel FM FM) (F : ℝ → FM → FM) : Prop :=
  ∀ b ∈ delays, ∀ L : ℝ, 0 < L →
    oneTestAccess (fun μ => (K (1-b).toNNReal μ).map (F b)) L

/-- Only the specific two-inequality target is used below. -/
def targetReach (K : ℝ≥0 → Kernel FM FM) (F : ℝ → FM → FM) : Prop :=
  ∀ b ∈ delays, ∀ L : ℝ, 0 < L → ∀ M δ : ℝ, 0 < M → 0 < δ →
    ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ box L, p ≤ ((K (1-b).toNNReal μ).map (F b)).real (target M δ)

theorem reach_from_zoom {K : ℝ≥0 → Kernel FM FM} [∀ t, IsMarkovKernel (K t)]
    {F : ℝ → FM → FM} (zoom : ZoomInputs K F) (access : zoomAccess K F) : targetReach K F := by
  intro b hb L hl M δ hm hδ
  exact target_access hm hδ (fun μ _ =>
    (Measure.isProbabilityMeasure_map_iff (zoom.meas b hb).aemeasurable).mpr inferInstance)
    (access b hb L hl)

def lastRestart (K : ℝ≥0 → Kernel FM FM) : Prop :=
  ∀ μ : FM, μ ≠ 0 → ∀ b ∈ delays, K 1 μ = (K (1-b).toNNReal μ).bind (K b.toNNReal)

theorem exists_delay {d : ℝ} (hd : 0 < d) :
    ∃ b ∈ delays, (d+1) * Real.sqrt b < 1 := by
  let r := 1 / (d+5)
  have rp : 0 < r := by unfold r; positivity
  have ru : r < 1/4 := (div_lt_div_iff₀ (by linarith : 0 < d+5) (by norm_num)).mpr (by linarith)
  refine ⟨r^2, ⟨by positivity, by nlinarith⟩, ?_⟩
  rw [Real.sqrt_sq rp.le, show r = 1/(d+5) by rfl, ← mul_div_assoc, div_lt_iff₀ (by linarith)]
  linarith

theorem box_lower {K : ℝ≥0 → Kernel FM FM} [∀ t, IsMarkovKernel (K t)]
    {F : ℝ → FM → FM} {k γ C A R : ℝ}
    (zoom : ZoomInputs K F) (access : targetReach K F) (restart : lastRestart K)
    (reg : ∀ μ, μ ≠ 0 → ∀ᵐ η ∂K 1 μ, η ∈ regularMeasures)
    (bands : positiveBands (K 1) k γ C) (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hc : 0 ≤ C) (hg : 0 ≤ γ) (hg' : γ < 1) :
    boxLower (K 1) := by
  obtain ⟨M,hm,hs⟩ := site_threshold bands reg hc hg hg'
  obtain ⟨d,δ,hd,hδ,ho⟩ := vacant_threshold surv ha hr hm
  obtain ⟨b,hb,small⟩ := exists_delay hd
  intro L hl
  let P := fun μ => (K (1-b).toNNReal μ).map (F b)
  have prob : ∀ μ ∈ box L, IsProbabilityMeasure (P μ) := fun μ _ =>
    (Measure.isProbabilityMeasure_map_iff (zoom.meas b hb).aemeasurable).mpr inferInstance
  refine uniform_pair_lower (target_meas M δ) prob (access b hb L hl M δ hm hδ)
    (fun η hη => hs η hη.1) ho ?_
  intro μ hμ
  have nz := hitBox_nonzero hl hμ
  exact zoom_pair_step zoom.event zoom.cross (zoom.meas b hb) (zoom.profile b hb)
    (zoom.law b hb) (restart μ nz b hb) (reg μ nz) hd small

theorem delay_sum {b : ℝ} (hb : b ∈ delays) : (1-b).toNNReal + b.toNNReal = 1 := by
  rw [← Real.toNNReal_add (by linarith [hb.2]) hb.1.le, sub_add_cancel, Real.toNNReal_one]

theorem canonical_facts.{v} {K : ℝ≥0 → Kernel FM FM} {γ : ℝ} (sol : canonicalData.{v} K γ) :
    (∀ t, IsMarkovKernel (K t)) ∧ uniformSmooth (K 1) ∧ 0 ≤ γ ∧ γ < 1 ∧ lastRestart K := by
  rcases sol with ⟨hg,rfl,pair⟩ | ⟨a,hg,rfl,pair⟩
  · refine ⟨fun _ => inferInstance, white_smooth hg (white_data hg pair).1,
      le_trans (by norm_num) hg.1, hg.2, ?_⟩
    intro μ nz b hb
    obtain ⟨Ω,m,P,p,F,ic,ir,W,V,X,Y,u,v,hx,hy,_⟩ := pair μ μ nz nz
    have e := white_chapman (white_start_iff.mp hy).2 (1-b).toNNReal b.toNNReal
    rw [delay_sum hb] at e
    exact e
  refine ⟨fun _ => inferInstance, jump_smooth hg (jump_data hg pair).1,
    (one_div_pos.mpr (zero_lt_one.trans a.property.1)).le.trans hg.1, hg.2, ?_⟩
  intro μ nz b hb
  obtain ⟨Ω,m,P,p,F,ic,ir,N,V,X,Y,u,v,hx,hy,_⟩ := pair μ μ nz nz
  have e := jump_chapman (jump_start_iff.mp hy).2 (1-b).toNNReal b.toNNReal
  rw [delay_sum hb] at e
  exact e

theorem canonical_hit_estimates.{v} {K : ℝ≥0 → Kernel FM FM} {F : ℝ → FM → FM}
    {k γ C A R : ℝ} (sol : canonicalData.{v} K γ) (zero : K 1 0 = Measure.dirac 0)
    (zoom : ZoomInputs K F) (access : targetReach K F)
    (bands : positiveBands (K 1) k γ C) (surv : positiveSurvival (K 1) A R)
    (ha : 0 ≤ A) (hr : 0 < R) (hc : 0 ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ μ, unitProbability (K 1) μ ≤ B * weight μ) ∧ boxLower (K 1) := by
  obtain ⟨B,hB,h⟩ := canonical_bands_upper K sol zero zoom.event bands surv ha hr hc
  obtain ⟨mark,⟨q,β,L,hq,hb,hl,s⟩,hg,hg',restart⟩ := canonical_facts sol
  have reg := fun μ hm => regular_from_smooth (s μ hm) (zero_lt_one.trans_le hq) hb hl
  exact ⟨B,hB,h,box_lower zoom access restart reg bands surv ha hr hc hg hg'⟩

end Unified.Local18
