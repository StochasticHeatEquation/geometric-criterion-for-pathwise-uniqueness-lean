import Unified.Local17.ShortMoment
import Unified.Local17.NarrowAccess
import Unified.Local17.IntermediateHit

/-! One fixed-scale access bound suffices for positivity of the entire
log-period average. The argument includes both endpoints b and 1. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v

def narrowLaw (K : Law) (k : ℝ) := ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ,
  Integrable (fun ν => moment ν 1) (full K k s μ) ∧
  (∫ ν, moment ν 1 ∂full K k s μ) = s ^ (-k) * moment μ 1

theorem short_hits_of_means {K : Law} {k b : ℝ}
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ) (narrow : narrowLaw K k)
    (sem : scaleLaw K k)
    (hb : b ∈ Ioo (0:ℝ) 1) (access : zoomAccess K k b) : shortHits K k b := by
  intro L hl ne
  obtain ⟨a,p,ha,hp,hit⟩ := narrow_access access hl ne
  let D := max 1 (b ^ (-k))
  have hd : 0 < D := zero_lt_one.trans_le (le_max_left _ _)
  have bound (s : ℝ) (hs : s ∈ Icc b 1) : s ^ (-k) ≤ D := by
    rcases le_total 0 (-k) with h|h
    · exact (Real.rpow_le_one (hb.1.trans_le hs.1).le hs.2 h).trans (le_max_left _ _)
    exact (Real.rpow_le_rpow_of_nonpos hb.1 hs.1 h).trans (le_max_right _ _)
  let W := D * (Real.sqrt 128 * L)
  have hw : 0 < W := by unfold W; positivity
  let M := (D/a + W)/(p/2)
  have hm : 0 < M := by unfold M; positivity
  have size : (D/a + W) / M ≤ p/2 := by
    rw [div_le_iff₀ hm, show p/2*M = D/a + W from mul_div_cancel₀ _ (half_pos hp).ne']
  refine ⟨M,p/2,hm,half_pos hp,fun s hs μ hμ => ?_⟩
  have sp := hb.1.trans_le hs.1
  let t := b/s
  have ht : t ∈ Icc b 1 := ⟨(le_div_iff₀ sp).mpr (mul_le_of_le_one_right hb.1.le hs.2),
    (div_le_one sp).mpr hs.1⟩
  have ss : s ∈ Ioc (0:ℝ) 1 := ⟨sp,hs.2⟩
  have tt : t ∈ Ioc (0:ℝ) 1 := ⟨hb.1.trans_le ht.1,ht.2⟩
  have eq : full K k t ∘ₖ full K k s = full K k b := by
    rw [sem s ss t tt,show s*t = b from mul_div_cancel₀ b sp.ne']
  have mass (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) (ν : FM) :
      IsProbabilityMeasure (full K k u ν) :=
    ⟨full_mass k ν (law u hu ν)⟩
  obtain ⟨iy,ey⟩ := wide_short (law s ss μ) sp k
  refine intermediate_hit (mass s ss μ) (mass t tt) (by rw [eq]; exact mass b ⟨hb.1,hb.2.le⟩ μ)
    ha hp hd hm size (by rw [eq]; exact hit μ hμ) iy ?_ ?_
  · rw [ey]
    have e : 1+127*s ∈ Icc (1:ℝ) 128 := ⟨by linarith,by linarith [hs.2]⟩
    exact mul_le_mul (bound s hs) ((wide_time e μ).trans
      (mul_le_mul_of_nonneg_left hμ.2 (Real.sqrt_nonneg _)))
      (integral_nonneg fun _ => heatKernel_nonneg _ _) hd.le
  · intro ν
    obtain ⟨iz,ez⟩ := narrow t tt ν
    exact ⟨iz,ez.trans_le (mul_le_mul_of_nonneg_right (bound t ht)
      (integral_nonneg fun _ => heatKernel_nonneg _ _))⟩

theorem short_hits_of_access {K : Law} {α k b : ℝ}
    (starts : ∀ μ, atStart.{v} K α μ) (sem : scaleLaw K k)
    (hb : b ∈ Ioo (0:ℝ) 1) (access : zoomAccess K k b) : shortHits K k b := by
  exact short_hits_of_means (fun s hs μ => (starts μ).heat s hs)
    (fun _ hs μ => (starts μ).narrow hs k) sem hb access

end Unified.Local17.Physical

#check Unified.Local17.Physical.narrowLaw
#print axioms Unified.Local17.Physical.narrowLaw
#check Unified.Local17.Physical.short_hits_of_means
#print axioms Unified.Local17.Physical.short_hits_of_means
#check Unified.Local17.Physical.short_hits_of_access
#print axioms Unified.Local17.Physical.short_hits_of_access
