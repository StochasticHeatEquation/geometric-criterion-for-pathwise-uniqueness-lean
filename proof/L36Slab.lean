import L36Ordinary
import Unified.ManyLog.Many

/- Identification on the original biased law, including the zero denominator
case. Time conversion for the later observation is used only on the slab. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair.ToMany
open Local16
open Local17.Physical (powerIndex)

universe w
variable {α γ : ℝ} (p : ManyLog.Pair.{w} α γ) (W : ManyLog.Windows) (i : ℕ)

theorem original_mass : total p.inc = p.m := by
  have h : total (p.base+p.inc) - total p.base = p.m := p.initial_mass
  rwa [total_add,add_sub_cancel_left] at h

theorem biased_ball (s x r : ℝ) {G : Set p.Ω} (hg : MeasurableSet G) :
    (∫ ω, G.indicator (p.piBall s x r) ω ∂p.Q) =
      ∫ ω in G, piB p.X p.Y s.toNNReal (ball x r) ω ∂Q p.P p.X p.Y p.m := by
  rw [← integral_indicator hg]
  have ac : p.Q ≪ p.P := withDensity_absolutelyContinuous _ _
  have ord := (pair_of_paths (b:=p.coef) p.upper p.lower).ord
  apply integral_congr_ae
  filter_upwards [ord.filter_mono ac.ae_le] with ω h
  by_cases hω : ω ∈ G
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    exact congrArg (fun z : ℝ => z / M p.X p.Y s.toNNReal ω)
      (diff_eq (h s.toNNReal) (ball x r)).symm
  · rw [indicator_of_notMem hω,indicator_of_notMem hω]

theorem ancestor_eq :
    W.ancestor p i =
      bracket (fromGrid p.P p.X p.Y p.m (ManyLog.h i) (W.u i) (powerIndex α γ) W.H W.C₂) := by
  unfold ManyLog.Windows.ancestor ManyLog.Windows.bracket ManyLog.Windows.slab bracket
  apply integral_congr_ae
  filter_upwards with t
  apply integral_congr_ae
  filter_upwards with x
  have my := ((pair_of_paths (b:=p.coef) p.upper p.lower).ay
    (ManyLog.Windows.s₀ i t).toNNReal).mono (p.F.le _) le_rfl
  have hg : MeasurableSet (W.A p i t x) :=
    measurableSet_le ((meas_heat ((2*W.H+4)*W.u i) x).comp my) measurable_const
  exact biased_ball p (ManyLog.Windows.s₀ i t) x (W.r i) hg

theorem time_eq {t : ℝ} (ht : t ∈ times) :
    (W.s₁ i t).toNNReal = s₁ (ManyLog.h i) (W.u i) t := by
  have hh : ManyLog.h i ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have h₀ : 0 ≤ t-ManyLog.h i := by linarith [ht.1]
  have h₁ : 0 ≤ W.s₁ i t := add_nonneg h₀ (W.u_pos i).le
  apply NNReal.eq
  change ((W.s₁ i t).toNNReal : ℝ) = (s₁ (ManyLog.h i) (W.u i) t : ℝ)
  refine (Real.coe_toNNReal _ h₁).trans ?_
  change t-ManyLog.h i+W.u i = (s₁ (ManyLog.h i) (W.u i) t : ℝ)
  rw [s₁,s₀,NNReal.coe_add,Real.coe_toNNReal _ h₀,Real.coe_toNNReal _ (W.u_pos i).le]

theorem first_mass_eq :
    W.firstMass p i =
      bracket (toGrid p.P p.X p.Y p.m (ManyLog.h i) (W.u i) (powerIndex α γ)
        W.H W.C₀ W.first) := by
  unfold ManyLog.Windows.firstMass ManyLog.Windows.bracket ManyLog.Windows.slab bracket
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (show MeasurableSet times from measurableSet_Icc)] with t ht
  apply integral_congr_ae
  filter_upwards with x
  have my := ((pair_of_paths (b:=p.coef) p.upper p.lower).ay (W.s₁ i t).toNNReal).mono
    (p.F.le _) le_rfl
  have hg : MeasurableSet (W.E p i t x) :=
    (measurableSet_le ((meas_heat (W.H*W.u i) x).comp my) measurable_const).inter
      (measurableSet_le measurable_const ((meas_mass
        (show MeasurableSet (ball x (W.r i)) from measurableSet_Ioo)).comp my))
  change (∫ ω, W.firstAt p i t x ω ∂p.Q) =
    finalValue p.P p.X p.Y p.m (s₁ (ManyLog.h i) (W.u i) t)
      (W.u i) (powerIndex α γ) x W.H W.C₀ W.first
  rw [← time_eq W i ht]
  exact biased_ball p (W.s₁ i t) x (W.r i) hg

end Unified.VisitPair.ToMany
