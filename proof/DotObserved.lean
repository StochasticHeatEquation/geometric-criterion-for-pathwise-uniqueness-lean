import DotIdentify
import G23OriginalLimit

/-! Encoding the original nonnegative paths as G23 two-norm fields.
The array is only reindexed and the field witnesses are selected by
the underlying path coordinate. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray Group17.Noise
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (LocalField)
open SHEClosed.Actual.PathSpace (path path_meas field_known display)
open SHEClosed.Actual.PathSpace.Group08
open SHEClosed.Actual.Limit (start represent_box)
open SHEClosed.Actual.Tight hiding State
open G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
variable {m : ℕ} {a γ : ℝ} {D : Type} [MeasurableSpace D] [TopologicalSpace D]
  [BorelSpace D] [PolishSpace D]

abbrev Path := SHEClosed.Actual.PathSpace.Space

def embedPath (x : Path) : E slabs := by
  let y := fun T : ℕ => (relabel (slab_clock T).symm (x.val (T+1)).1,
    relabel (slab_clock T).symm (x.val (T+1)).2)
  refine ⟨y,SHEClosed.Actual.PathSpace.value (SHEClosed.Actual.PathSpace.read x),?_,?_⟩
  · exact NNReal.continuous_coe.measurable.comp (SHEClosed.Actual.PathSpace.valid x).borel
  · intro T
    exact ⟨relabel_rep (slab_clock T).symm (SHEClosed.Actual.PathSpace.first x (T+1)),
      relabel_rep (slab_clock T).symm (SHEClosed.Actual.PathSpace.next x (T+1))⟩

theorem embedPath_cont : Continuous embedPath := by
  apply Continuous.subtype_mk
  refine continuous_pi fun T => ?_
  exact ((continuous_relabel (q:=1) (slab_clock T).symm).comp
    (SHEClosed.Actual.PathSpace.coord_cont (T+1)).fst).prodMk
      ((continuous_relabel (q:=2) (slab_clock T).symm).comp
        (SHEClosed.Actual.PathSpace.coord_cont (T+1)).snd)

def toObserved (e : D → ℕ → ℝ) (x : D × Vec m) : Observed slabs m :=
  (fun i => embedPath (x.2 i),e x.1)

theorem toObserved_cont {e : D → ℕ → ℝ} (he : Continuous e) :
    Continuous (toObserved (m:=m) e) :=
  (continuous_pi fun i => embedPath_cont.comp
    ((continuous_apply i).comp continuous_snd)).prodMk (he.comp continuous_fst)

def raw {Ω : Type*} (v : Fin m → Paths.Field Ω) (A : Ω → ℕ → ℝ) (ω : Ω) :
    Observed slabs m := (fun i => embedPath (path (v i) ω),A ω)

theorem raw_realized {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {v : Fin m → Paths.Field Ω}
    (hp : ∀ i, Paths.PredictableField F.predictable (v i))
    (hl : ∀ i, LocalField P (v i)) (A : Ω → ℕ → ℝ) :
    Realized P F (raw v A) v := by
  refine ⟨hp,?_⟩
  intro i T
  have he := represent_box SHEClosed.Actual.PathSpace.coords
    (SHEClosed.Actual.PathSpace.limit_rep (hp i) (hl i)) (hp i) (↑(T+1 : ℕ))
  filter_upwards [he] with ω hw
  apply relabel_rep (slab_clock T).symm
  refine (SHEClosed.Actual.PathSpace.first (path (v i) ω) (T+1)).trans ?_
  filter_upwards [hw] with z hz using congrArg (fun y : ℝ≥0 => (y:ℝ)) hz

structure Family (m : ℕ) where
  S : G23.JointLaw.Space.{u}
  Y : Fin m → Paths.Process S.Ω
  v : Fin m → Paths.Field S.Ω

def Family.vec (q : Family m) (ω : q.S.Ω) : Vec m := fun i => path (q.v i) ω

def Family.input (q : Family m) (s : Scheme a) (γ : ℝ) (ν : Fin m → State) :=
  ∃ d : ClockRoot.Driver q.S.P q.S.ℱ a, ∀ i, SchemePath d s γ (ν i) (q.Y i) (q.v i)

theorem Family.realized {q : Family m} {s : Scheme a} {ν : Fin m → State}
    (h : q.input s γ ν) (A : q.S.Ω → ℕ → ℝ) :
    Realized q.S.P q.S.ℱ (raw q.v A) q.v := by
  have hp (i) := Group02.RegDensity.pred (h.choose_spec i)
  exact raw_realized hp (fun i => SHEClosed.Actual.Limit.represented_local
    SHEClosed.Actual.PathSpace.coords (Group02.RegDensity.represented (h.choose_spec i)) (hp i)) A

theorem Family.past {q : Family m} {s : Scheme a} {ν : Fin m → State}
    (h : q.input s γ ν) (t : ℝ≥0) :
    Measurable[q.S.ℱ t] (Group17.Noise.view m t ∘ q.vec) := by
  apply @Measurable.of_eval q.S.Ω (Fin m) (fun _ => SeqR) (q.S.ℱ t) _
  intro j
  have hv := Group02.RegDensity.pred (h.choose_spec j)
  have hr := Group02.RegDensity.represented (h.choose_spec j)
  apply @Measurable.of_eval q.S.Ω Obs (fun _ => ℝ) (q.S.ℱ t) _
  rintro ⟨k,c⟩
  by_cases hz : 2 ≤ c.1 ∧ start k c ≤ t
  · simp only [Function.comp_apply,Group17.Noise.view,pastField,ite_eq_left hz]
    exact (field_known hv hr hz.1 k).mono (q.S.ℱ.mono hz.2) le_rfl
  · simp only [Function.comp_apply,Group17.Noise.view,pastField,ite_eq_right hz]
    exact measurable_const

end DotIntegrals.Regularization
end
