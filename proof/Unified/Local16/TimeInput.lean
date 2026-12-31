import Unified.Local16.TimeDynamic
import Unified.Local16.TiltMild
import Unified.Local16.HeatSource

open MeasureTheory ProbabilityTheory Set Filter Topology Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace Unified.Local16.Control

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] {c : Control a} {l : ℝ}
  {D : MarkedPRM a P F} {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}
  {I Z : ℝ≥0 → Ω → ℝ} {Q : ℝ≥0 → Measure Ω} {T : ℝ≥0}

open Unified.Gaussian Unified.Local16.WeakTime Unified.BridgeScale Unified.Tail
variable {φ ψ : Mild.Family} {B : ℝ} {f : Mild.Test}

def testInput (γ : ℝ) (u : Paths.Field Ω) (f : Mild.Test) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  f (s,y) * (u s ω y : ℝ)^γ

omit m in
theorem test_mark (γ : ℝ) (u : Paths.Field Ω) (f : Mild.Test) :
    marked (testInput γ u f) = timeMarkField γ u f := by
  funext z
  rw [marked,testInput,smul_eq_mul,mul_comm]
  rfl

theorem test_pred (hu : Paths.PredictableField F.predictable u) (γ : ℝ) (hf : Measurable f) :
    Measurable[F.predictable.prod (borel ℝ)] (fun p : (ℝ≥0 × Ω) × ℝ =>
      testInput γ u f p.1.2 p.1.1 p.2) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) := hu
  have ht : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => p.1.1) :=
    (SheTheorem.Picard.predictable_time (F := F)).comp measurable_fst
  exact (hf.comp (ht.prodMk measurable_snd)).mul ((measurable_coe_nnreal_real.comp hm).pow_const _)

theorem test_clock [F.IsRightContinuous] (hs : LocalSolution D c.γ μ X u)
    (hf : Mild.Good f) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, noiseClock a (testInput c.γ u f) T ω < ∞ := by
  obtain ⟨_,b,hb⟩ := hf
  have ha := zero_lt_one.trans a.property.1
  have hg := (one_div_pos.mpr ha).le.trans c.admissible.1
  have hk := ENNReal.rpow_ne_top_of_nonneg ha.le (ENNReal.ofReal_ne_top (r := b))
  filter_upwards [hs.global_clock] with ω hw
  have hh := ENNReal.mul_ne_top hk (hw T).ne
  rw [Clock.spaceTime,lintegral_prod _ (Clock.measurable_power hs.paths.predictable _ ω).aemeasurable,
    ← lintegral_const_mul' _ _ hk] at hh
  rw [noiseClock_eq,Tail.clock,NNReal.coe_zero]
  refine lt_of_le_of_lt (lintegral_mono fun s => ?_) (lt_top_iff_ne_top.mpr hh)
  dsimp only
  rw [← lintegral_const_mul' _ _ hk]
  apply lintegral_mono
  intro y
  simp only [testInput,Clock.power,eNorm_mul,ENNReal.mul_rpow_of_nonneg _ _ ha.le,
    Real.eNorm_of_nonneg (Real.rpow_nonneg (NNReal.coe_nonneg _) _)]
  rw [← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg _) hg,ENNReal.ofReal_coe_nnreal,
    mul_comm a.val c.γ,ENNReal.rpow_mul]
  have hj : ‖f (s.toNNReal,y)‖ₑ ≤ ENNReal.ofReal b := by
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal (hb _)
  exact mul_le_mul_left (ENNReal.rpow_le_rpow hj ha.le) _

omit m in
theorem test_correction (c : Control a) (l : ℝ) (u : Paths.Field Ω) (f : Mild.Test)
    (ω : Ω) (p : Point) :
    c.field l u (ω,p) • marked (testInput c.γ u f) (ω,p) =
      f (p.1,p.2.1) * c.correction l u (fun _ => 1) ω p := by
  simp only [test_mark,smul_eq_mul,timeMarkField,correction,markField]
  ring

theorem test_integrable (c : Control a) (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hf : Mild.Good f) (T : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun p => c.field l u (ω,p) • marked (testInput c.γ u f) (ω,p))
      (before T) (intensity a) := by
  obtain ⟨hm,b,hb⟩ := hf
  have hi := c.correction_integrable hl hu (measurable_const (a := (1:ℝ))) (B := 1)
    (fun _ => by simp) ω T
  rw [funext (c.test_correction l u f ω)]
  have hg : Measurable (fun p : Point => f (p.1,p.2.1)) :=
    hm.comp (measurable_fst.prodMk measurable_snd.fst)
  refine Integrable.congr (hi.mul_bdd hg.aestronglyMeasurable (ae_of_all _ fun p => hb _)) ?_
  exact ae_of_all _ fun _ => mul_comm _ _

theorem test_bias (c : Control a) (hl : 0 < l) (hu : Paths.PredictableField F.predictable u)
    (hf : Mild.Good f) (T : ℝ≥0) (ω : Ω) :
    IntegrableOn (fun s : ℝ => ∫ y, c.spatial u (fun x => f (s.toNNReal,x)) ω s.toNNReal y)
      (Ioc (0:ℝ) T) volume ∧
    c.biasIntegral l u (marked (testInput c.γ u f)) T ω =
      ∫ s in Ioc (0:ℝ) T, ∫ y, c.spatial u (fun x => f (s.toNNReal,x)) ω s.toNNReal y := by
  let : SigmaFinite timeMeasure := SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  have hi := c.test_integrable hl hu hf T ω
  rw [IntegrableOn,before_intensity] at hi
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hp : NNReal.toReal ⁻¹' Ioc (0:ℝ) T = Ioc 0 T := by ext; simp
  have hsub : Ioc (0:ℝ) T ⊆ range NNReal.toReal := by
    rw [NNReal.range_coe]; exact fun _ h => h.1.le
  rw [he.integrableOn_iff_comap hsub,hp,biasIntegral,before_intensity,integral_prod _ hi,← time_strip T
    (fun s => ∫ y, c.spatial u (fun x => f (s,x)) ω s y)]
  simp only [Function.comp_def,Real.toNNReal_coe]
  suffices hv : (fun s => ∫ p, c.field l u (ω,s,p) • marked (testInput c.γ u f) (ω,s,p)
      ∂volume.prod (marks a)) =ᵐ[timeMeasure.restrict (Ioc 0 T)]
      fun s => ∫ y, c.spatial u (fun x => f (s,x)) ω s y from
    ⟨hi.integral_prod_left.congr hv,integral_congr_ae hv⟩
  filter_upwards [hi.prod_right_ae] with s hs
  rw [integral_prod _ hs]
  apply integral_congr_ae
  filter_upwards with y
  simp only [test_mark,timeMarkField,smul_eq_mul,field,
    mul_comm (tilt a _ _ _ _ _ _ _)]
  exact (drift_mark a hl c.δ c.N c.γ (c.A y) (f (s,y)) (NNReal.coe_nonneg (u s ω y))).2

end Unified.Local16.Control
