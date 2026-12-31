import CMMixAdapted
import Unified.Local16.StrongSharedKernel
import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! Match the audited B106 reader and coefficient exactly. The white
record is in driver units. The rational observations fed to SolutionMap
are in standard noise units, before the factor sqrt 2. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open Unified Unified.Local16
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (WhitePath)
open SHEUnified.Group22.PathReader (leftDensity)
open G23.JointLaw (WhiteData WhiteLaw whiteRecord white_meas)
namespace DotCM.Mix
open Canon
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    (W : WhiteNoise P F) [F.IsComplete P] [F.IsRightContinuous]
    {ξ γ : ℝ}

def whole {ξ : ℝ} (hξ : 0 < ξ) : Strong.Fixed 2 :=
  ⟨ξ,hξ,univ,by infer_instance,fun h => (lt_irrefl _ h).elim,fun _ => rfl⟩

def admissible {γ : ℝ} (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1) : RootAux.Admissible 2 γ :=
  ⟨by norm_num,le_rfl,hγ.1,hγ.2⟩

def inflate (a : Code) : WhiteData :=
  fun i => Real.sqrt 2 * a (i.val.1.1,i.val.1.2,i.val.2.1,i.val.2.2)

theorem inflate_meas : Measurable inflate :=
  measurable_pi_iff.mpr fun _ => measurable_const.mul (measurable_pi_apply _)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem inflate_full (ω : Ω) : inflate (Couple.whiteCode W ω) = whiteRecord W ω := rfl

def solution (f : Strong.Reader WhiteData) : SolutionMap :=
  fun μ a => (f (μ,inflate a)).val

theorem solution_meas {f : Strong.Reader WhiteData} (hf : Measurable f) :
    Measurable (Function.uncurry (solution f)) :=
  measurable_subtypeVal.comp (hf.comp (measurable_fst.prodMk (inflate_meas.comp measurable_snd)))

theorem test_eq (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (X : Paths.Process Ω) (ψ : ℝ → ℝ) :
    tested ξ γ X ψ =
      Gaussian.integrand 1 (amplitude (whole hξ).scheme γ (leftDensity X)) (fun p => ψ p.2) := by
  funext t ω y
  have hx := (leftDensity X t ω y).coe_nonneg
  have hv : 0 ≤ ((leftDensity X t ω y : ℝ) + ξ)^γ - ξ^γ :=
    sub_nonneg.mpr (Real.rpow_le_rpow hξ.le (le_add_of_nonneg_left hx) (by linarith [hγ.1]))
  rw [tested_eq,max_eq_right hx]
  simp only [Gaussian.integrand,amplitude,whole,Strong.Fixed.scheme,mem_univ,if_true,
    Real.coe_toNNReal _ hv,Real.rpow_one]

theorem of_white (hξ : 0 < ξ) {μ : FiniteMeasure ℝ} {X : Paths.Process Ω}
    (x : WhitePath W (whole hξ).scheme γ μ X (leftDensity X)) :
    OrdinarySolution W ξ γ (fun _ => μ) X := by
  have hx := Strong.white_random (b:=whole hξ) x
  refine ⟨hx.data,fun ψ hψ => ?_⟩
  rw [test_eq hξ x.range]
  exact ⟨Gaussian.predictable_integrand
    (amplitude_pred (whole hξ).scheme γ hx.data.predictable) 1
      (hψ.1.continuous.measurable.comp measurable_snd),hx.equation ψ hψ⟩

def includeCont (x : C(ℝ≥0,Strong.State)) : Strong.Cad := ⟨x,x.continuous.isCadlag⟩

theorem includeCont_emb : MeasurableEmbedding includeCont := by
  letI := Strong.Stamp.state_polish
  letI := TopologicalSpace.upgradeIsCompletelyMetrizable Strong.State
  have hm : Measurable includeCont := by
    apply Measurable.subtype_mk
    exact measurable_pi_iff.mpr fun t => ContinuousMap.measurable_eval t
  apply hm.measurableEmbedding
  intro x y h
  exact ContinuousMap.ext (congrFun (congrArg Subtype.val h))

theorem continuous_event : MeasurableSet {x : Strong.Cad | Continuous x.val} := by
  have he : {x : Strong.Cad | Continuous x.val} = range includeCont := by
    ext x
    exact ⟨fun h => ⟨⟨x.val,h⟩,rfl⟩,by rintro ⟨y,rfl⟩; exact y.continuous⟩
  rw [he]
  exact includeCont_emb.measurableSet_range

variable {ρ : Measure WhiteData} {K : Strong.Laws WhiteData} [IsMarkovKernel K]
    {f : Strong.Reader WhiteData}
    (ν : Measure (FiniteMeasure ℝ)) [IsProbabilityMeasure ν]

def readCad (f : Strong.Reader WhiteData) (z : Sample W ν) : Strong.Cad :=
  f (start W ν z,whiteRecord (driver W ν) z)

theorem cad_meas (hf : Measurable f) : Measurable (readCad W ν f) :=
  hf.comp ((input_meas W ν).snd.prodMk (white_meas (driver W ν)))

theorem ordinary_track (f : Strong.Reader WhiteData) :
    ordinary W ν (solution f) = Strong.track (readCad W ν f) := rfl

theorem section_solution (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hf : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K f)
    (μ : FiniteMeasure ℝ) :
    OrdinarySolution W ξ γ (fun _ => μ)
      (fun t ω => ordinary W ν (solution f) t (slice W ν μ ω)) :=
  of_white W hξ (Strong.realize_white W μ (b:=whole hξ) (admissible hγ) hf)

set_option maxHeartbeats 1200000 in
theorem random_paths (hξ : 0 < ξ) (hγ : 1/(2:ℝ) ≤ γ ∧ γ < 1)
    (hf : Strong.RepresentsFamily (WhiteLaw.{0} (whole hξ).regular γ) ρ K f) :
    let X := ordinary W ν (solution f)
    Shift.RandomPaths (law W ν) (history W ν) 2 (start W ν) X (leftDensity X) := by
  let X := ordinary W ν (solution f)
  let Y := readCad W ν f
  have hs := fun μ => (section_solution W ν hξ hγ hf μ).data
  have hm := cad_meas W ν hf.measurable
  have ha : Adapted (history W ν) X := by
    intro t
    exact mixture_adapted W ν t
      ((measurable_pi_apply t).comp (solution_meas hf.measurable)) (fun μ => (hs μ).adapted t)
  refine ⟨ha,?_,ae_of_all _ (fun z => (Y z).property),fun _ => ?_,
    SHEUnified.Group22.PathReader.predictable ha,Strong.valid_product hm ?_⟩
  · apply up W ν (measurableSet_eq_fun
      ((ha 0).mono ((history W ν).le _) le_rfl) (input_meas W ν).snd)
    exact ae_of_all _ fun μ => (hs μ).initial
  · apply up W ν (hm continuous_event)
    exact ae_of_all _ fun μ => (hs μ).gaussian rfl
  · apply up W ν (hm Strong.valid_meas)
    refine ae_of_all _ fun μ => ?_
    filter_upwards [Measure.ae_ae_of_ae_prod (hs μ).leftDensity] with ω hω
    exact (Strong.scan_agrees (ω:=ω) (x:=Y (slice W ν μ ω)) (hs μ).predictable hω).1

end DotCM.Mix
#check @DotCM.Mix.inflate_meas
#print axioms DotCM.Mix.inflate_meas
#check @DotCM.Mix.inflate_full
#print axioms DotCM.Mix.inflate_full
#check @DotCM.Mix.solution_meas
#print axioms DotCM.Mix.solution_meas
#check @DotCM.Mix.test_eq
#print axioms DotCM.Mix.test_eq
#check @DotCM.Mix.of_white
#print axioms DotCM.Mix.of_white
#check @DotCM.Mix.includeCont_emb
#print axioms DotCM.Mix.includeCont_emb
#check @DotCM.Mix.continuous_event
#print axioms DotCM.Mix.continuous_event
#check @DotCM.Mix.cad_meas
#print axioms DotCM.Mix.cad_meas
#check @DotCM.Mix.ordinary_track
#print axioms DotCM.Mix.ordinary_track
#check @DotCM.Mix.section_solution
#print axioms DotCM.Mix.section_solution
#check @DotCM.Mix.random_paths
#print axioms DotCM.Mix.random_paths
