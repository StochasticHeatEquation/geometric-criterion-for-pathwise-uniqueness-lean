import Unified.ManyLog.Profiles
import Unified.Local16.RealProjection

/-! Projection at deterministic physical times, including vanishing likelihood.
Use both filtration times separately. No reversal of absolute continuity. -/
noncomputable section
open MeasureTheory ProbabilityTheory SheTheorem Set Filter Topology
open scoped NNReal ENNReal
namespace Unified.ManyLog
open Unified.Local16
universe u₁
variable {α γ : ℝ}

theorem ball_measurable (x r : ℝ) : Measurable (fun μ : FiniteMeasure ℝ => ball μ x r) :=
  ((Measure.measurable_coe measurableSet_Ioo).comp measurable_subtypeVal).ennreal_toReal

theorem heat_measurable {s : ℝ} (hs : 0 < s) (x : ℝ) :
    Measurable (fun μ : FiniteMeasure ℝ => heat μ s x) := by
  have h : Measurable (fun y : ℝ => heatKernel s (x-y)) :=
    (continuous_heatKernel hs).measurable.comp (measurable_const.sub measurable_id)
  have m : Measurable (fun μ : FiniteMeasure ℝ => μ.toMeasure) := measurable_subtypeVal
  convert ((Measure.measurable_lintegral h.ennreal_ofReal).comp m).ennreal_toReal using 1
  funext μ
  exact integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => heatKernel_nonneg _ _)
    h.aestronglyMeasurable

namespace Pair
variable (p : Pair.{u₁} α γ) (ha : RootAux.Admissible α γ)

def raw (s x r : ℝ) (ω : p.Ω) := ball (p.gap s ω) x r

theorem mass_meas (t : ℝ≥0) : Measurable[p.F t] (p.M t) := by
  have he : p.M t = fun ω => p.m * p.D t ω := funext fun ω => (p.mass_eq t ω).symm
  rw [he]
  exact measurable_const.mul (p.martingale.1 t).measurable

include ha

theorem order_all :
    ∀ᵐ ω ∂p.P, ∀ t, (p.Y t ω).toMeasure ≤ (p.X t ω).toMeasure :=
  Ordinary.strong_order p.coef ha p.upper p.lower

theorem raw_meas (s x r : ℝ) : Measurable[p.F s.toNNReal] (p.raw s x r) :=
  (ball_measurable x r).comp
    (gap_adapted (Ordinary.weak p.upper).adapted (Ordinary.weak p.lower).adapted
      (p.order_all ha) s.toNNReal)

theorem pi_meas (s x r : ℝ) : Measurable[p.F s.toNNReal] (p.piBall s x r) :=
  (p.raw_meas ha s x r).div (p.mass_meas s.toNNReal)

theorem raw_bounds (s x r : ℝ) :
    ∀ᵐ ω ∂p.P, 0 ≤ p.raw s x r ω ∧ p.raw s x r ω ≤ p.M s.toNNReal ω := by
  filter_upwards [p.order_all ha,p.nonneg ha] with ω ho hn
  have hm : 0 ≤ p.M s.toNNReal ω := by
    rw [← p.mass_eq]
    exact mul_nonneg p.m_pos.le (hn s.toNNReal)
  refine ⟨measureReal_nonneg,?_⟩
  calc
    _ ≤ (p.gap s ω).toMeasure.real univ := measureReal_mono (subset_univ _)
    _ = _ := by
      rw [measureReal_def]
      change (((p.X s.toNNReal ω : Measure ℝ) -
        (p.Y s.toNNReal ω : Measure ℝ)) univ).toReal = _
      rw [gap_total _ _ (ho _)]
      exact ENNReal.toReal_ofReal hm

theorem raw_int (s x r : ℝ) : Integrable (p.raw s x r) p.P := by
  have h := (p.martingale.integrable s.toNNReal).const_mul p.m
  refine h.mono' ((p.raw_meas ha s x r).mono (p.F.le _) le_rfl).aestronglyMeasurable ?_
  filter_upwards [p.raw_bounds ha s x r] with ω hw
  rw [Real.norm_of_nonneg hw.1,p.mass_eq]
  exact hw.2

theorem pi_bounds (s x r : ℝ) : ∀ᵐ ω ∂p.Q, p.piBall s x r ω ∈ Icc (0:ℝ) 1 := by
  have hac : p.Q ≪ p.P := withDensity_absolutelyContinuous _ _
  filter_upwards [(p.raw_bounds ha s x r).filter_mono hac.ae_le] with ω hw
  change p.raw s x r ω / p.M s.toNNReal ω ∈ Icc (0:ℝ) 1
  rcases (hw.1.trans hw.2).eq_or_lt with hz|hp
  · simp [← hz]
  exact ⟨div_nonneg hw.1 hp.le,(div_le_one hp).mpr hw.2⟩

theorem pi_int (s x r : ℝ) : Integrable (p.piBall s x r) p.Q := by
  let _ := p.law_probability ha
  refine (integrable_const (1:ℝ)).mono'
    ((p.pi_meas ha s x r).mono (p.F.le _) le_rfl).aestronglyMeasurable ?_
  filter_upwards [p.pi_bounds ha s x r] with ω hw
  rw [Real.norm_of_nonneg hw.1]
  exact hw.2

theorem project (s x r : ℝ) (hs : s.toNNReal ≤ 2)
    {B : Set p.Ω} (hB : MeasurableSet[p.F s.toNNReal] B) :
    (∫ ω, B.indicator (p.piBall s x r) ω ∂p.Q) =
      (∫ ω, B.indicator (p.raw s x r) ω ∂p.P) / p.m := by
  have hB' := p.F.le _ _ hB
  rw [integral_indicator hB',integral_indicator hB',
    Q,real_project p.martingale (p.nonneg ha) hs hB (p.pi_meas ha s x r),← integral_div]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae (p.raw_bounds ha s x r)] with ω hw
  change (p.M s.toNNReal ω / p.m) * (p.raw s x r ω / p.M s.toNNReal ω) =
    p.raw s x r ω / p.m
  by_cases hz : p.M s.toNNReal ω = 0
  · have h0 := le_antisymm (hw.2.trans_eq hz) hw.1
    simp [hz,h0]
  rw [div_mul_eq_mul_div,mul_div_cancel₀ _ hz]

theorem discard (s x r U : ℝ) (hs : s.toNNReal ≤ 2)
    {E : Set p.Ω} (he : MeasurableSet[p.F s.toNNReal] E) :
    (∫ ω, E.indicator (p.piBall s x r) ω ∂p.Q) ≤
    (∫ ω, (E ∩ {z | p.M s.toNNReal z ≤ U}).indicator (p.piBall s x r) ω ∂p.Q) +
      p.Q.real {ω | ∃ t ≤ (2:ℝ≥0), U < p.M t ω} := by
  let _ := p.law_probability ha
  let bad := {ω | U < p.M s.toNNReal ω}
  have hm := (p.mass_meas s.toNNReal).mono (p.F.le _) le_rfl
  have hb : MeasurableSet bad := measurableSet_lt measurable_const hm
  have hE := p.F.le _ _ he
  have hg := hE.inter (measurableSet_le hm (measurable_const (a:=U)))
  have hi := p.pi_int ha s x r
  have hi' : Integrable (bad.indicator (1:p.Ω → ℝ)) p.Q :=
    (integrable_const _).indicator hb
  refine le_trans ?_ (add_le_add le_rfl
    (measureReal_mono (μ:=p.Q) (s₁:=bad) (fun ω hω => ⟨s.toNNReal,hs,hω⟩)))
  rw [← integral_indicator_one hb,← integral_add (hi.indicator hg) hi']
  apply integral_mono_ae (hi.indicator hE) ((hi.indicator hg).add hi')
  filter_upwards [p.pi_bounds ha s x r] with ω hw
  by_cases h : U < p.M s.toNNReal ω
  · by_cases h' : ω ∈ E <;> simp [bad,h,h',not_le.mpr h,hw.2]
  · by_cases h' : ω ∈ E <;> simp [bad,h,h',le_of_not_gt h]

end Pair

namespace Windows
variable (w : Windows) (d : Data α γ) (p : Pair.{u₁} α γ)
def keep (i : ℕ) (t x : ℝ) : Set p.Ω :=
  w.E p i t x ∩ {ω | p.M (w.s₁ i t).toNNReal ω ≤ w.massUnit α γ i}

theorem E_meas (i : ℕ) (t x : ℝ) :
    MeasurableSet[p.F (w.s₁ i t).toNNReal] (w.E p i t x) := by
  have hy := (Ordinary.weak p.lower).adapted (w.s₁ i t).toNNReal
  have hh := mul_pos (by linarith [w.H_large] : 0 < w.H) (w.u_pos i)
  exact (measurableSet_le ((heat_measurable hh x).comp hy) measurable_const).inter
    (measurableSet_le measurable_const ((ball_measurable x (w.r i)).comp hy))

theorem keep_meas (i : ℕ) (t x : ℝ) :
    MeasurableSet[p.F (w.s₁ i t).toNNReal] (w.keep p i t x) :=
  (w.E_meas p i t x).inter (measurableSet_le (p.mass_meas _) measurable_const)

theorem hit_meas (i l : ℕ) (t x : ℝ) (hle : (w.s₁ i t).toNNReal ≤ (w.time d i l t).toNNReal) :
    MeasurableSet[p.F (w.time d i l t).toNNReal] (w.E p i t x ∩ w.G d p i l t x) := by
  have hy := (Ordinary.weak p.lower).adapted (w.time d i l t).toNNReal
  have hh := mul_pos (by norm_num : (0:ℝ) < 2) (w.u_pos i)
  refine (p.F.mono hle _ (w.E_meas p i t x)).inter ?_
  exact (measurableSet_le ((ball_measurable x (w.R*w.r i)).comp hy) measurable_const).inter
    (measurableSet_le ((heat_measurable hh x).comp hy) measurable_const)
end Windows
end Unified.ManyLog
