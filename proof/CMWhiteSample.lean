import CMGaussianEquation

/-! Predictable fields of the two genuine paths after the cut, in
the local time/space units; both are zero on zero-weight inputs. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16
open G23.JointLaw (WhiteLaw)
open SHEUnified.Group22.PathReader (leftDensity)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable [F.IsComplete P] [F.IsRightContinuous] {ξ γ : ℝ}
    {ρ : Measure WhiteData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws WhiteData} [IsMarkovKernel K] {r : Strong.Reader WhiteData}

open Unified.Local17 SHEUnified.Group11
open SHEUnified.Group11.Source (Z Prefix)
open scoped Unified.Conv

open Classical

def atZoom (w : WhiteData → ℝ) (h : ℝ≥0) (k x : ℝ)
    (X : Paths.Process Ω) (v : Ω × Z) : ℝ :=
  if 0 < w (whiteRecord W v.1) then
    (h:ℝ)^(-k) * (leftDensity X (h*v.2.1) v.1 (x + Real.sqrt h * v.2.2) : ℝ)
  else 0

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem atZoom_nonneg (w : WhiteData → ℝ) (h : ℝ≥0) (k x : ℝ)
    (X : Paths.Process Ω) (v : Ω × Z) : 0 ≤ atZoom W w h k x X v := by
  dsimp only [atZoom]
  split <;> positivity

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem atZoom_meas {w : WhiteData → ℝ} (mw : Measurable w) (h : ℝ≥0) (k x : ℝ)
    {G : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    (hu : Paths.PredictableField G.predictable (leftDensity X)) :
    Measurable (atZoom W w h k x X) := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => leftDensity X p.1.1 p.1.2 p.2) :=
    Measurable.mono hu (MeasurableSpace.prod_mono (predictable_le_ambient G) le_rfl) le_rfl
  have mv : Measurable (fun p : Ω × Z => ((h*p.2.1,p.1),x + Real.sqrt h * p.2.2)) :=
    ((measurable_const.mul measurable_snd.fst).prodMk measurable_fst).prodMk
      (measurable_const.add (measurable_const.mul measurable_snd.snd))
  have hw : Measurable (fun p : Ω × Z => w (whiteRecord W p.1)) :=
    (mw.comp (white_meas W)).comp measurable_fst
  exact Measurable.ite (measurableSet_lt measurable_const hw)
    ((measurable_const (a:=((h:ℝ)^(-k)))).mul ((hm.comp mv).coe_nnreal_real)) measurable_const

theorem both_meas (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hr : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) {h : ℝ≥0} (hh : 0 < h)
    {w : WhiteData → ℝ} (mw : Measurable[arrayPast W s] w) (k x : ℝ) :
    let B := physical s h x
    let V := newWhite W s
    let g := initialAt W r μ s
    let C := atCut B (physical_bounds s hh x).2.1
    let X := fun t ω => solution r (g ω) (Couple.whiteCode V ω) t
    let Y := translated V g (solution r) C
    Measurable (atZoom W w h k x X) ∧ Measurable (atZoom W w h k x Y) := by
  intro B V g C X Y
  have hw := mw.mono (arrayPast_le W s) le_rfl
  obtain ⟨hB,hs,_⟩ := physical_bounds s hh x
  obtain ⟨_,ho,_,_,hp,_⟩ := gaussian_source_at_cut W hξ hγ hr μ B hB hs
  exact ⟨atZoom_meas W hw h k x ho.data.predictable,atZoom_meas W hw h k x hp.predictable⟩

end DotCM.Mix
#check @DotCM.Mix.atZoom_nonneg
#print axioms DotCM.Mix.atZoom_nonneg
#check @DotCM.Mix.atZoom_meas
#print axioms DotCM.Mix.atZoom_meas
#check @DotCM.Mix.both_meas
#print axioms DotCM.Mix.both_meas
