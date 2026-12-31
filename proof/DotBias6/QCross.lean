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

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

def crossTest (D : MarkedPRM a P F) (R : Ω → ℝ≥0 → ℝ → ℝ) (g : Ω × Point → ℝ)
    (z : Ω × Point) := g z * cenPast D R g z

theorem cross_formula (w : QWindow a F R v g) {ω : Ω}
    (hi : Integrable (fun p => g (ω,p)) (D.N ω)) (p : Point) :
    let b := pastRaw (D.N ω) (fun q => g (ω,q)) p.1 -
      pastRaw (intensity a) (fun q => weighted R g (ω,q)) p.1
    crossTest D R g (ω,p) = g (ω,p) * b ∧
      weighted R (crossTest D R g) (ω,p) = weighted R g (ω,p) * b := by
  by_cases h : 0 < p.1
  · simp [crossTest,weighted,cenPast_eq hi (int_mu w.tilt ω) p h,mul_assoc]
  · simp [crossTest,weighted,w.start (ω,p) (le_of_not_gt h)]

theorem cross_finite (c : QCamp D Q R T) (w : QWindow a F R v g) (hv : v ≤ T) :
    (∫⁻ ω, ∫⁻ p, ENNReal.ofReal |weighted R (crossTest D R g) (ω,p)| ∂intensity a ∂Q) ≠ ∞ := by
  letI := c.probability
  let U := fun ω => totalAbs (D.N ω) (fun p => g (ω,p))
  obtain ⟨C,hC,hb⟩ := totalAbs_bound w.tilt
  have hU : (∫⁻ ω, U ω ∂Q) ≠ ∞ := by
    unfold U totalAbs
    rw [c.abs_eq w.orig.pred (fun z hz => w.stop z (hv.trans_lt hz))]
    exact totalAbs_fin w.tilt
  have hfin : (∫⁻ ω, (U ω+C)*C ∂Q) ≠ ∞ := by
    rw [lintegral_mul_const' _ _ hC, lintegral_add_right _ measurable_const,lintegral_const,
        measure_univ,mul_one]
    exact ENNReal.mul_ne_top (ENNReal.add_ne_top.mpr ⟨hU,hC⟩) hC
  refine ne_top_of_le_ne_top hfin (lintegral_mono_ae ?_)
  filter_upwards [int_N c.ac D w.orig] with ω hi
  have hw := int_mu w.tilt ω
  refine le_trans ?_ (mul_le_mul_right (hb ω) (U ω + C))
  unfold totalAbs
  have hm : Measurable (fun p => ENNReal.ofReal |weighted R g (ω,p)|) :=
    (w.tilt.pred.measurable.comp (measurable_prodMk_left (x := ω))).norm.ennreal_ofReal
  dsimp only
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro p
  dsimp only
  rw [(cross_formula w hi p).2,abs_mul,mul_comm,ENNReal.ofReal_mul (abs_nonneg _)]
  apply mul_le_mul_left
  refine (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans ?_
  rw [ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact add_le_add (totalAbs_past hi _) ((totalAbs_past hw _).trans (hb ω))

theorem cross_mean [F.IsComplete P] (c : QCamp D Q R T)
    (w : QWindow a F R v g) (hv : v ≤ T) :
    let U := fun ω => ∫ p, crossTest D R g (ω,p) ∂D.N ω
    let V := fun ω => ∫ p, weighted R (crossTest D R g) (ω,p) ∂intensity a
    Integrable U Q ∧ Integrable V Q ∧ (∫ ω, U ω ∂Q) = ∫ ω, V ω ∂Q := by
  have h : MarkedPredictable F (crossTest D R g) :=
    Measurable.mul w.orig.pred (cenPast_pred w.orig w.tilt.pred)
  apply c.signed h (fun z ht => by simp [crossTest,w.stop z (hv.trans_lt ht)])
    _ _ (cross_finite c w hv)
  · filter_upwards [int_N c.ac D w.orig,c.ac.ae_le D.sigmaFinite_ae] with ω hi hn
    letI := hn
    refine ((cross_integrable hi hi).sub (cross_integrable hi (int_mu w.tilt ω))).congr ?_
    filter_upwards with p
    rw [(cross_formula w hi p).1,mul_sub]
    rfl
  · filter_upwards [int_N c.ac D w.orig,c.ac.ae_le D.sigmaFinite_ae] with ω hi hn
    letI := hn
    have hw := int_mu w.tilt ω
    refine ((cross_integrable hw hi).sub (cross_integrable hw hw)).congr ?_
    filter_upwards with p
    rw [(cross_formula w hi p).2,mul_sub]
    rfl

#print axioms cross_mean
end DotBias6
