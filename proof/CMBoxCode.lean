import CMWhiteSample

/-! A Borel field on the product of the actual cut statistics and
the complete fresh noise record. No adaptedness assumption on the
shifted path is needed. -/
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

open SHEUnified.Group22.PathReader (fromPath fromPath_measurable)

def rawCode (u : NoiseRecord) (i : Couple.WhiteIndex) := u (Couple.whiteRect i)

theorem rawCode_meas : Measurable rawCode :=
  measurable_pi_iff.mpr (fun i => measurable_pi_apply _)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem rawCode_shift (B : NoiseSet) (ω : Ω) :
    rawCode (translate (unitCell B) (totalWhite W ω)) = translatedCode W B ω := by
  funext i
  rw [rawCode,translate,cell_overlap]
  rfl

abbrev Data0 := Strong.State × ℝ

def ordinaryCode (r : Strong.Reader WhiteData) (h : ℝ≥0) (k x : ℝ)
    (p : (Data0 × NoiseRecord) × Z) : ℝ :=
  if 0 < p.1.1.2 then
    (h:ℝ)^(-k) * (fromPath (h*p.2.1) (solution r p.1.1.1 (rawCode p.1.2))
      (x+Real.sqrt h*p.2.2) : ℝ)
  else 0

theorem ordinaryCode_nonneg (r : Strong.Reader WhiteData) (h : ℝ≥0) (k x : ℝ)
    (p : (Data0 × NoiseRecord) × Z) : 0 ≤ ordinaryCode r h k x p := by
  unfold ordinaryCode
  split <;> positivity

theorem ordinaryCode_meas (mr : Measurable r) (h : ℝ≥0) (k x : ℝ) :
    Measurable (ordinaryCode r h k x) := by
  have m₁ : Measurable (fun p : (Data0 × NoiseRecord) × Z =>
      solution r p.1.1.1 (rawCode p.1.2)) :=
    (solution_meas mr).comp (measurable_fst.fst.fst.prodMk (rawCode_meas.comp measurable_fst.snd))
  have m₂ : Measurable (fun p : (Data0 × NoiseRecord) × Z =>
      ((h*p.2.1,solution r p.1.1.1 (rawCode p.1.2)),x+Real.sqrt h*p.2.2)) :=
    ((measurable_const.mul measurable_snd.fst).prodMk m₁).prodMk
      (measurable_const.add (measurable_const.mul measurable_snd.snd))
  have m₃ : Measurable (fun p : (Data0 × NoiseRecord) × Z => p.1.1.2) :=
    measurable_fst.fst.snd
  exact Measurable.ite (measurableSet_lt measurable_const m₃)
    ((measurable_const (a:=((h:ℝ)^(-k)))).mul
      ((fromPath_measurable.comp m₂).coe_nnreal_real)) measurable_const

end DotCM.Mix
#check @DotCM.Mix.rawCode_meas
#print axioms DotCM.Mix.rawCode_meas
#check @DotCM.Mix.rawCode_shift
#print axioms DotCM.Mix.rawCode_shift
#check @DotCM.Mix.ordinaryCode_nonneg
#print axioms DotCM.Mix.ordinaryCode_nonneg
#check @DotCM.Mix.ordinaryCode_meas
#print axioms DotCM.Mix.ordinaryCode_meas
