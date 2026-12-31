import DotBias6.QWindow
import DotBias6.QSigned
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Stable.Laplace Unified.Local16 Unified.Tail Unified.BridgeScale
open scoped NNReal ENNReal RealInnerProductSpace Classical
noncomputable section
namespace DotBias6

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {a : Index}
  {P Q : Measure Ω} {R : Ω → ℝ≥0 → ℝ → ℝ} {r v T : ℝ≥0}
  {G : Set Ω} {g : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ} {l : ℝ}
  {A B : ℝ≥0∞}

variable {f : Ω × Point → ℝ} [IsProbabilityMeasure P] {D : MarkedPRM a P F}

theorem sw_dom (hg : SimpleWindow a F g) (hf : MarkedPredictable F f)
    (h : ∀ z, |f z| ≤ |g z|) : SimpleWindow a F f := by
  obtain ⟨B,hB⟩ := hg.bounded
  obtain ⟨W,hW⟩ := hg.support
  refine ⟨hf,⟨B,fun z => le_trans (h z) (hB z)⟩,⟨W,fun z hz => ?_⟩⟩
  simpa [hW z hz] using h z

theorem QWindow.dom (w : QWindow a F R v g) (c : QCamp D Q R T)
    (hf : MarkedPredictable F f) (h : ∀ z, |f z| ≤ |g z|) :
    QWindow a F R v f where
  orig := sw_dom w.orig hf h
  tilt := sw_dom w.tilt (c.pred_w hf) (fun z => by
    simp only [weighted,abs_mul]
    exact mul_le_mul_of_nonneg_left (h z) (abs_nonneg _))
  stop z ht := by simpa [w.stop z ht] using h z
  start z ht := by simpa [w.start z ht] using h z

def byTime (t : ℝ≥0) (g : Ω × Point → ℝ) (z : Ω × Point) :=
  if z.2.1 ≤ t then g z else 0

theorem byTime_pred (t : ℝ≥0) (hg : MarkedPredictable F g) :
    MarkedPredictable F (byTime t g) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  have ht : Measurable (fun p : ℝ≥0 × Ω => p.1) := SheTheorem.Picard.predictable_time (F := F)
  exact Measurable.ite (measurableSet_le (ht.comp measurable_fst) measurable_const) hg measurable_const

theorem QWindow.byTime (w : QWindow a F R v g) (c : QCamp D Q R T) (t : ℝ≥0) :
    QWindow a F R v (DotBias6.byTime t g) := by
  apply w.dom c (byTime_pred _ w.orig.pred)
  intro z
  unfold DotBias6.byTime
  split <;> simp

theorem QWindow.after (w : QWindow a F R v g) (c : QCamp D Q R T)
    (hG : MeasurableSet[F r] G) : QWindow a F R v ((futureSet r G).indicator g) := by
  apply w.dom c (w.orig.pred.futureSet hG)
  intro z
  by_cases h : z ∈ futureSet r G <;> simp [h]

theorem center_mean (c : QCamp D Q R T) (w : QWindow a F R v g) (hv : v ≤ T) (t : ℝ≥0) :
    Integrable (cen D R g t) Q ∧ (∫ ω, cen D R g t ω ∂Q) = 0 := by
  letI := c.probability
  have h := w.byTime c t
  have hs := c.signed h.orig.pred (fun z ht => h.stop z (hv.trans_lt ht))
    (int_N c.ac D h.orig) (ae_of_all Q (int_mu h.tilt)) (totalAbs_fin h.tilt)
  have he : cen D R g t = fun ω => (∫ p, byTime t g (ω,p) ∂D.N ω) -
      ∫ p, weighted R (byTime t g) (ω,p) ∂intensity a := by
    funext ω
    rw [cen,← integral_indicator (before_meas t),← integral_indicator (before_meas t)]
    refine congrArg₂ (· - ·) ?_ ?_ <;> apply integral_congr_ae <;> filter_upwards with p <;>
      by_cases hp : p.1 ≤ t <;> simp [weighted,byTime,indicator,before,hp]
  rw [he]
  exact ⟨hs.1.sub hs.2.1, (integral_sub hs.1 hs.2.1).trans (sub_eq_zero.mpr hs.2.2)⟩

#print axioms center_mean
#print axioms QWindow.after
end DotBias6
