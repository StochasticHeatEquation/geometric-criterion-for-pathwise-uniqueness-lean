import CMSlice
import Actual.Causal

/-! A fixed-start section is adapted by B106. To obtain adaptedness with
a random start we resample all future coordinates independently. The
resampled observable agrees with the original almost surely. Fubini
selects one frozen future for almost all starts simultaneously. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
open Canon
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {E : Type*} [n : MeasurableSpace E]
    (W : WhiteNoise P F) (ν : Measure E) [IsProbabilityMeasure ν]

open Unified.Couple (WhiteIndex whiteRect whiteCode measurable_whiteCode)

abbrev Code := WhiteIndex → ℝ

def before (t : ℝ≥0) (ω : Ω) : Code := fun i => W.value (leftSet (whiteRect i) t) ω

def after (t : ℝ≥0) (ω : Ω) : Code := fun i => W.value (rightSet (whiteRect i) t) ω

theorem before_known (t : ℝ≥0) : Measurable[F t] (before W t) :=
  @Measurable.of_eval Ω WhiteIndex (fun _ => ℝ) (F t) _ _
    (fun i => W.past t (leftSet (whiteRect i) t) (fun _ h => h.2))

theorem after_future (t : ℝ≥0) : Measurable[futureNoise W.value t] (after W t) := by
  refine @Measurable.of_eval Ω WhiteIndex (fun _ => ℝ) (futureNoise W.value t) _ _ ?_
  intro i
  apply Measurable.of_comap_le
  exact le_iSup (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (t:ℝ) < p.1} =>
    MeasurableSpace.comap (W.value B.val) inferInstance)
    ⟨rightSet (whiteRect i) t,fun _ h => h.2⟩

theorem after_meas (t : ℝ≥0) : Measurable (after W t) :=
  Measurable.of_eval fun i => W.measurable (rightSet (whiteRect i) t)

theorem cut_code (t : ℝ≥0) :
    ∀ᵐ ω ∂P, whiteCode W ω = before W t ω + after W t ω := by
  filter_upwards [ae_all_iff.mpr fun i => split_white W (whiteRect i) t] with ω h using funext h

variable {A : Type*} [MeasurableSpace A] [MeasurableEq A]

theorem refresh (t : ℝ≥0) {f : Code → A} (hf : Measurable f)
    (ha : Measurable[F t] (f ∘ whiteCode W)) :
    ∀ᵐ z ∂P.prod P, f (whiteCode W z.1) = f (before W t z.1 + after W t z.2) := by
  let X := fun ω => (f (whiteCode W ω),before W t ω)
  let R := after W t
  have hX : Measurable[F t] X := ha.prodMk (before_known W t)
  have mx := hX.mono (F.le t) le_rfl
  have mr : Measurable R := after_meas W t
  have hi : IndepFun X R P := by
    change Indep (MeasurableSpace.comap X inferInstance) (MeasurableSpace.comap R inferInstance) P
    rw [Indep_iff]
    exact fun B C hB hC => (Indep_iff ..).mp (W.future t) B C
      (hX.comap_le _ hB) ((after_future W t).comap_le _ hC)
  have hl : P.map (fun ω => (X ω,R ω)) = (P.prod P).map (Prod.map X R) :=
    ((indepFun_iff_map_prod_eq_prod_map_map mx.aemeasurable mr.aemeasurable).mp hi).trans
      (Measure.map_prod_map P P mx mr)
  let D := {z : (A × Code) × Code | z.1.1 = f (z.1.2 + z.2)}
  have hD : MeasurableSet D :=
    measurableSet_eq_fun measurable_fst.fst (hf.comp (measurable_fst.snd.add measurable_snd))
  have hh : ∀ᵐ y ∂P.map (fun ω => (X ω,R ω)), y ∈ D := by
    apply (ae_map_iff (mx.prodMk mr).aemeasurable hD).mpr
    filter_upwards [cut_code W t] with ω hw using congrArg f hw
  rw [hl] at hh
  exact (ae_map_iff (mx.prodMap mr).aemeasurable hD).mp hh

variable [F.IsComplete P] [F.IsRightContinuous]

theorem mixture_adapted (t : ℝ≥0) {f : E × Code → A} (hf : Measurable f)
    (ha : ∀ a, Measurable[F t] (fun ω => f (a,whiteCode W ω))) :
    Measurable[history W ν t]
      (fun z => f (start W ν z,whiteCode (driver W ν) z)) := by
  let D := {p : E × Ω × Ω | f (p.1,whiteCode W p.2.1) =
    f (p.1,before W t p.2.1 + after W t p.2.2)}
  have mb := (before_known W t).mono (F.le t) le_rfl
  have md : MeasurableSet D :=
    measurableSet_eq_fun
      (hf.comp (measurable_fst.prodMk ((measurable_whiteCode W).comp measurable_snd.fst)))
      (hf.comp (measurable_fst.prodMk
        ((mb.comp measurable_snd.fst).add ((after_meas W t).comp measurable_snd.snd))))
  have hall : ∀ᵐ z ∂ν.prod (P.prod P), z ∈ D := by
    apply (Measure.ae_prod_iff_ae_ae md).mpr
    exact ae_of_all _ fun a =>
      refresh W t (hf.comp ((measurable_const (a:=a)).prodMk measurable_id)) (ha a)
  have mp : MeasurePreserving (fun p : Ω × E × Ω => (p.2.1,p.2.2,p.1))
      (P.prod (ν.prod P)) (ν.prod (P.prod P)) :=
    (measurePreserving_prodAssoc ν P P).comp Measure.measurePreserving_swap
  obtain ⟨ω',hω'⟩ := (Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae hall)).exists
  let V := driver W ν
  have hr : Measurable[history W ν t] (fun z => f (start W ν z,before V t z + after W t ω')) :=
    hf.comp ((start_past W ν t).prodMk ((before_known V t).add measurable_const))
  have mo := (history W ν).le t
  have he : (fun z => f (start W ν z,whiteCode V z)) =ᵐ[law W ν]
      (fun z => f (start W ν z,before V t z + after W t ω')) := by
    apply up W ν (measurableSet_eq_fun
      (hf.comp ((input_meas W ν).snd.prodMk (measurable_whiteCode V))) (hr.mono mo le_rfl))
    exact Measure.ae_ae_of_ae_prod hω'
  exact (aug_meas hr he).mono (aug_filter (P:=law W ν) (history W ν) t) le_rfl

end DotCM.Mix
#check @DotCM.Mix.before_known
#print axioms DotCM.Mix.before_known
#check @DotCM.Mix.after_future
#print axioms DotCM.Mix.after_future
#check @DotCM.Mix.after_meas
#print axioms DotCM.Mix.after_meas
#check @DotCM.Mix.cut_code
#print axioms DotCM.Mix.cut_code
#check @DotCM.Mix.refresh
#print axioms DotCM.Mix.refresh
#check @DotCM.Mix.mixture_adapted
#print axioms DotCM.Mix.mixture_adapted
