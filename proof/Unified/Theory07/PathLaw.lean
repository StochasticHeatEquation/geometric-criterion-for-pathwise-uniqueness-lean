import Unified.Theory07.FrozenLoss
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Probability.Process.FiniteDimensionalLaws
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.MeasureTheory.Constructions.Polish.Basic

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped NNReal ENNReal Topology Function
noncomputable section
namespace Unified.Theory07.Killing
set_option maxHeartbeats 1000000
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {W : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {a : ℝ}

open TopologicalSpace
abbrev PathR := C(ℝ≥0, ℝ)
def coord (t : ℝ≥0) (w : PathR) := w t
variable {Q R : Measure PathR}

def samples (w : PathR) (i : ℕ) := w (denseSeq ℝ≥0 i)

theorem samples_embedding : MeasurableEmbedding samples := by
  have hm : Measurable samples := Measurable.of_eval fun _ => ContinuousMap.measurable_eval _
  apply hm.measurableEmbedding
  intro w z e
  exact ContinuousMap.coe_injective ((denseRange_denseSeq ℝ≥0).equalizer
    w.continuous z.continuous e)

def pathOf (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : PathR := by
  classical
  exact if h : Continuous (fun t => W t ω) then ⟨_,h⟩ else 0

omit [IsProbabilityMeasure P] in
theorem pathOf_ae (h : IsBrownianReal W P) :
    ∀ᵐ ω ∂P, ∀ t, pathOf W ω t = W t ω := by
  filter_upwards [h.cont] with ω hw t
  simp [pathOf,hw]

omit [IsProbabilityMeasure P] in
theorem pathOf_meas (h : IsBrownianReal W P) : AEMeasurable (pathOf W) P := by
  apply samples_embedding.aemeasurable_comp_iff.mp
  apply AEMeasurable.of_eval
  intro i
  exact (h.aemeasurable (denseSeq ℝ≥0 i)).congr
    ((pathOf_ae h).mono fun _ hw => (hw _).symm)

def wiener (W : ℝ≥0 → Ω → ℝ) (P : Measure Ω) : Measure PathR := P.map (pathOf W)

theorem wiener_prob (h : IsBrownianReal W P) : IsProbabilityMeasure (wiener W P) :=
  (Measure.isProbabilityMeasure_map_iff (pathOf_meas h)).mpr inferInstance

omit [IsProbabilityMeasure P] in
theorem wiener_coord (h : IsBrownianReal W P) :
    IsBrownianReal coord (wiener W P) where
  hasLaw I := by
    refine ⟨(Finset.measurable_restrict I |>.comp
      (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)).aemeasurable,?_⟩
    unfold wiener
    rw [AEMeasurable.map_map_of_aemeasurable _ (pathOf_meas h)]
    · refine (Measure.map_congr ?_).trans (h.hasLaw I).map_eq
      filter_upwards [pathOf_ae h] with ω hw
      exact funext fun i => hw i
    · exact (Finset.measurable_restrict I |>.comp
        (Measurable.of_eval fun t => ContinuousMap.measurable_eval t)).aemeasurable
  cont := Eventually.of_forall fun w => w.continuous

theorem path_law_unique (h : IsBrownianReal coord Q) (g : IsBrownianReal coord R) :
    Q = R := by
  let f : PathR → ℝ≥0 → ℝ := fun w t => w t
  have hf : Measurable f := Measurable.of_eval fun t => ContinuousMap.measurable_eval t
  have he (S : Measure PathR) (hs : IsBrownianReal coord S) :
      IsProjectiveLimit (α := fun _ : ℝ≥0 => ℝ) (S.map f) BrownianReal.projectiveFamily := by
    intro I
    rw [Measure.map_map (Finset.measurable_restrict _) hf]
    exact (hs.hasLaw I).map_eq
  have hm := (he Q h).unique (he R g)
  let e := fun x : ℝ≥0 → ℝ => fun i => x (denseSeq ℝ≥0 i)
  have hem : Measurable e := Measurable.of_eval fun _ => measurable_pi_apply _
  apply samples_embedding.map_injective
  simpa only [Measure.map_map hem hf] using! congrArg (Measure.map e) hm

omit [IsProbabilityMeasure P] in
theorem path_law (h : IsBrownianReal W P) (g : IsBrownianReal coord Q) :
    HasLaw (pathOf W) Q P :=
  ⟨pathOf_meas h,path_law_unique (wiener_coord h) g⟩

def past (T : ℝ≥0) (w : PathR) : PathR :=
  ⟨fun t => w (min t T),by fun_prop⟩
def future (T : ℝ≥0) (w : PathR) : PathR :=
  ⟨fun t => w (T+t) - w T,by fun_prop⟩

theorem past_meas (T : ℝ≥0) : Measurable (past T) :=
  ContinuousMap.measurable_iff_eval.mpr fun _ => ContinuousMap.measurable_eval _

theorem future_meas (T : ℝ≥0) : Measurable (future T) :=
  ContinuousMap.measurable_iff_eval.mpr fun t =>
    (ContinuousMap.measurable_eval (T+t)).sub (ContinuousMap.measurable_eval T)

theorem future_law (h : IsBrownianReal coord Q) (T : ℝ≥0) :
    HasLaw (future T) Q Q := by
  apply (path_law (h.shift T) h).congr
  filter_upwards [pathOf_ae (h.shift T)] with w hw
  exact ContinuousMap.ext fun t => (hw t).symm

theorem independent_paths (h : IsBrownianReal coord Q) (T : ℝ≥0) :
    IndepFun (past T) (future T) Q := by
  let A (x : Iic T → ℝ) := samples_embedding.invFun
    (fun i => x ⟨min (denseSeq ℝ≥0 i) T,mem_Iic.mpr (min_le_right _ _)⟩)
  let B (x : ℝ≥0 → ℝ) := samples_embedding.invFun (fun i => x (denseSeq ℝ≥0 i))
  have ha : Measurable A := samples_embedding.measurable_invFun.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hb : Measurable B := samples_embedding.measurable_invFun.comp
    (Measurable.of_eval fun _ => measurable_pi_apply _)
  have hp : A ∘ (fun w (v : Iic T) => coord v w) = past T :=
    funext fun w => samples_embedding.leftInverse_invFun (past T w)
  have hf : B ∘ (fun w v => coord (T+v) w - coord T w) = future T :=
    funext fun w => samples_embedding.leftInverse_invFun (future T w)
  rw [← hp,← hf]
  exact (h.indepFun_shift T).symm.comp ha hb

theorem split_paths [IsProbabilityMeasure Q] (h : IsBrownianReal coord Q) (T : ℝ≥0) :
    Q.map (fun w => (past T w,future T w)) = (Q.map (past T)).prod Q := by
  rw [(independent_paths h T).map_prod_eq_prod_map_map (past_meas T).aemeasurable
    (future_meas T).aemeasurable,(future_law h T).map_eq]

#print axioms samples_embedding
#print axioms pathOf_ae
#print axioms pathOf_meas
#print axioms wiener_prob
#print axioms wiener_coord
#print axioms path_law_unique
#print axioms path_law
#print axioms past_meas
#print axioms future_meas
#print axioms future_law
#print axioms independent_paths
#print axioms split_paths
end Unified.Theory07.Killing
