import Unified.DotTakeover.OccupationTail
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
open Strong (Fixed)
open G23.JointLaw (Joint WhiteData MarkedData WhiteLaw MarkedLaw)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable Strong.cad_standard

/-- The original uniform short-Laplace input, without assuming exact
comparison for any particular random start. -/
def ShortLaplace {E : Type} [MeasurableSpace E] (Q : FM → ProbabilityMeasure (Joint E))
    (v : ℝ≥0) (η : ℝ) (B : Set ℝ) (a C e : ℝ) : Prop :=
  ∀ μ ν : FM, 0 ≤ Fval Q v η B μ-Fval Q v η B (μ+ν) ∧
    Fval Q v η B μ-Fval Q v η B (μ+ν) ≤ Fval Q v η B μ*(C*(v:ℝ)^(-a)*obs ν univ+e)

theorem Fval_bounds {E : Type} [MeasurableSpace E] (Q : FM → ProbabilityMeasure (Joint E))
    (v : ℝ≥0) {η : ℝ} (hη : 0 < η) {B : Set ℝ} (hB : MeasurableSet B) (μ : FM) :
    0 ≤ Fval Q v η B μ ∧ Fval Q v η B μ ≤ 1 := by
  unfold Fval
  constructor
  · exact integral_nonneg fun ν => (laplace_bounds hη B ν).1
  · have h := integral_mono (laplace_integrable (P:=(ClosedWindow.terminal v (Q μ) : Measure FM))
      measurable_id hη hB) (integrable_const (1:ℝ)) (fun ν => (laplace_bounds hη B ν).2)
    simpa using h

theorem restr_mass (ν : FM) {A : Set ℝ} (hA : MeasurableSet A) :
    obs (restr ν A) univ = obs ν A := by
  unfold obs restr
  change (ν.toMeasure.restrict A).real univ = _
  simp [Measure.real,Measure.restrict_apply MeasurableSet.univ]

theorem split_laplace {E : Type} [MeasurableSpace E] (Q : FM → ProbabilityMeasure (Joint E))
    {v : ℝ≥0} (hv : 0 < v) {η : ℝ} (hη : 0 < η) (x : ℝ)
    {q D a C e : ℝ} (hq : 0 < q) (hD : (v:ℝ) ≤ D) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hShort : ShortLaplace Q v η (Metric.ball x q) a C e)
    (hCompare : ∀ μ ν : FM, 0 ≤ Fval Q v η (Metric.ball x q) μ-Fval Q v η (Metric.ball x q) (μ+ν) ∧
      η*(Fval Q v η (Metric.ball x q) μ-Fval Q v η (Metric.ball x q) (μ+ν)) ≤ heatObs ν v (Metric.ball x q))
    (X Y : FM) (ho : Y.toMeasure ≤ X.toMeasure) :
    η*(Fval Q v η (Metric.ball x q) Y-Fval Q v η (Metric.ball x q) X) ≤
      η*(C*(v:ℝ)^(-a)*obs (gap X Y) (Metric.ball x (2*q))+e) +
      (2*Real.exp (-(q^2)/(4*D)))*obs (gap X Y) univ := by
  let ν := gap X Y
  let A := Metric.ball x (2*q)
  let νi := restr ν A
  let νo := restr ν Aᶜ
  have hsum : (Y+νi)+νo = X := by
    rw [add_assoc,show νi+νo = ν from split_gap ν measurableSet_ball,gap_add X Y ho]
  have h1 := (hShort Y νi).2
  have hi : obs νi univ = obs ν A := restr_mass _ measurableSet_ball
  rw [hi] at h1
  have hF := Fval_bounds Q v hη (B:=Metric.ball x q) measurableSet_ball Y
  have hterm : 0 ≤ C*(v:ℝ)^(-a)*obs ν A+e := add_nonneg (mul_nonneg (mul_nonneg hC (Real.rpow_nonneg v.coe_nonneg _)) (observ_nonneg _ _)) he
  have h1' : Fval Q v η (Metric.ball x q) Y-Fval Q v η (Metric.ball x q) (Y+νi) ≤ C*(v:ℝ)^(-a)*obs ν A+e :=
    h1.trans (by simpa using mul_le_mul_of_nonneg_right hF.2 hterm)
  have h2 := (hCompare (Y+νi) νo).2
  rw [hsum] at h2
  have htail := heatObs_tail ν x hq (NNReal.coe_pos.mpr hv) hD
  have h2' := h2.trans htail
  calc
    _ = η*(Fval Q v η (Metric.ball x q) Y-Fval Q v η (Metric.ball x q) (Y+νi))+
        η*(Fval Q v η (Metric.ball x q) (Y+νi)-Fval Q v η (Metric.ball x q) X) := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1' hη.le) h2'

theorem white_split_laplace (b : Fixed 2) {γ : ℝ} (hγ : RootAux.Admissible 2 γ)
    {Q : FM → ProbabilityMeasure (Joint WhiteData)}
    (huQ : ∀ μ R, WhiteLaw.{0} b.regular γ μ R → R = Q μ)
    {v : ℝ≥0} (hv : 0 < v) {η : ℝ} (hη : 0 < η) (x : ℝ)
    {q D a C e : ℝ} (hq : 0 < q) (hD : (v:ℝ) ≤ D) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hShort : ShortLaplace Q v η (Metric.ball x q) a C e)
    (X Y : FM) (ho : Y.toMeasure ≤ X.toMeasure) :
    η*(Fval Q v η (Metric.ball x q) Y-Fval Q v η (Metric.ball x q) X) ≤
      η*(C*(v:ℝ)^(-a)*obs (gap X Y) (Metric.ball x (2*q))+e) +
      (2*Real.exp (-(q^2)/(4*D)))*obs (gap X Y) univ :=
  split_laplace Q hv hη x hq hD hC he hShort
    (fun μ ν => white_laplace_compare b hγ huQ μ ν hv hη measurableSet_ball) X Y ho

theorem marked_split_laplace (δ : Stable.Index) (b : Fixed δ.val) {γ : ℝ} (hγ : RootAux.Admissible δ.val γ)
    {Q : FM → ProbabilityMeasure (Joint MarkedData)}
    (huQ : ∀ μ R, MarkedLaw.{0} (α:=δ) b.regular γ μ R → R = Q μ)
    {v : ℝ≥0} (hv : 0 < v) {η : ℝ} (hη : 0 < η) (x : ℝ)
    {q D a C e : ℝ} (hq : 0 < q) (hD : (v:ℝ) ≤ D) (hC : 0 ≤ C) (he : 0 ≤ e)
    (hShort : ShortLaplace Q v η (Metric.ball x q) a C e)
    (X Y : FM) (ho : Y.toMeasure ≤ X.toMeasure) :
    η*(Fval Q v η (Metric.ball x q) Y-Fval Q v η (Metric.ball x q) X) ≤
      η*(C*(v:ℝ)^(-a)*obs (gap X Y) (Metric.ball x (2*q))+e) +
      (2*Real.exp (-(q^2)/(4*D)))*obs (gap X Y) univ :=
  split_laplace Q hv hη x hq hD hC he hShort
    (fun μ ν => marked_laplace_compare δ b hγ huQ μ ν hv hη measurableSet_ball) X Y ho

end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.split_laplace
#print axioms Unified.DotTakeover.Occupation.white_split_laplace
#print axioms Unified.DotTakeover.Occupation.marked_split_laplace

