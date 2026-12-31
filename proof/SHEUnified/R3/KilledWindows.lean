import SHEUnified.R3.SafeCoordinates
import SHEUnified.R3.OrderedScan
import SHEUnified.R3.CountableStarts

open MeasureTheory Set Filter Topology Unified.Theory14 Unified.Theory14.Dual
open Unified.Theory14.Candidates
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P]
    {L : Model D} {N : ℤ → Ω → Measure Raw} {f : Profile}

theorem killed_at_window (C : CommonDriver L P F N) (T : ℝ≥0) (R : ℝ) (hf : Nonneg D f) :
    let G := Killed.drift L
    let M := window T N
    Layer L P F T M R f (stop G R T M f) (post G R T M f) (pre G R T M f) :=
  layer (Killed.drift L) R (C.axis T).toSite (window_adapted C.adapted T)
    (fun x _ => Killed.move_cont L x) hf

/-- Assemble the stopped integral law for the actual accepted-list
recursion. The threshold at the first crossing uses the pre-state. -/
theorem killed_at_level (C : CommonDriver L P F N) (T : ℝ≥0) (R : ℝ)
    (hf : Nonneg D f) (hR : mass L f < R) :
    let G := Killed.drift L
    let M := window T N
    StoppedChain L T P F M f R (stop G R T M f) (post G R T M f) (pre G R T M f) := by
  have hr : 0 ≤ R := le_trans (mul_nonneg L.hl.le (Finset.sum_nonneg hf)) hR.le
  have A := killed_at_window C T R hf
  refine ⟨hf,hR,A.stop,?_,A.before,?_,A.changes,?_,?_⟩
  · intro s i _
    exact (measurable_pi_apply i).comp (A.adapted s)
  · intro ω s _ _ i _
    exact (tendsto_pi_nhds.mp (A.left ω s)) i
  · filter_upwards [good_ae (C.axis T).toSite] with ω h i hi
    exact Killed.equation L R hf hr h i hi
  · exact ae_of_all _ fun ω => A.positive ω T

/-- The concrete family is created directly on the common driver.
No coupling, integrability or comparison of the layers is required. -/
def killedFamily (C : CommonDriver L P F N) (b : ℕ) (x : Start D) (hx : Dominated b x) :
    LayerFamily L P F N x.val where
  R := Killed.level L (constantStart D b).val
  τ := fun T n => stop (Killed.drift L) (Killed.level L (constantStart D b).val n) T (window T N) x.val
  X := fun T n => post (Killed.drift L) (Killed.level L (constantStart D b).val n) T (window T N) x.val
  U := fun T n => pre (Killed.drift L) (Killed.level L (constantStart D b).val n) T (window T N) x.val
  high := (Killed.levels L (f := (constantStart D b).val) (constantStart D b).property).2.2.2
  chain T n := killed_at_level C T _ x.property
    ((domain_mass L (x := x.val) (y := (constantStart D b).val) hx).trans_lt
      ((Killed.levels L (f := (constantStart D b).val) (constantStart D b).property).1 n))
  hit T n ω := ((killed_at_window C T (Killed.level L (constantStart D b).val n)
    (f := x.val) x.property).hit ω T).mp
  init T n := ae_of_all _ fun ω _ i _ =>
    congrFun ((killed_at_window C T (Killed.level L (constantStart D b).val n)
      (f := x.val) x.property).init ω) i
  coords T n := by
    filter_upwards [good_ae (C.axis T).toSite] with ω h hs
    exact safe_coordinates (f := x.val) (Killed.level L (constantStart D b).val n) x.property h hs

theorem killed_initial (C : CommonDriver L P F N) (b : ℕ) (x : Start D) (hx : Dominated b x)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) (i : ℤ) (_hi : i ∈ D) :
    (killedFamily C b x hx).X T n (0,ω) i = x.val i :=
  congrFun (post_initial (Killed.drift L) (Killed.level L (constantStart D b).val n)
    (f := x.val) x.property T (window T N) ω) i

theorem killed_right (C : CommonDriver L P F N) (b : ℕ) (x : Start D) (hx : Dominated b x)
    (T : ℝ≥0) (n : ℕ) (ω : Ω) (t : ℝ≥0) (i : ℤ) (_hi : i ∈ D) :
    ContinuousWithinAt (fun s => (killedFamily C b x hx).X T n (s,ω) i) (Ici t) t := by
  let R := Killed.level L (constantStart D b).val n
  exact (continuous_apply i).continuousAt.comp_continuousWithinAt
    (state_right L R x.val (records L T (window T N) R ω) t)

end SHEUnified.R3
