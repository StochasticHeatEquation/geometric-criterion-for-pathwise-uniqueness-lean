import SHEUnified.R3.LayerFamily

open MeasureTheory Filter Topology Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal
noncomputable section
namespace SHEUnified.R3

variable {D : Finset ℤ} {Ω : Type} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {ω : Ω} {f : ℤ → ℝ}

/-- Deterministic version of the trace transfer, usable for uncountably
many initial states without intersecting their exceptional sets. -/
theorem trace_on_record {R : ℝ} {τ : Ω → WithTop ℝ≥0} {X U : ℝ≥0 × Ω → ℤ → ℝ}
    [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    (C : StoppedChain L T P F (window T N) f R τ X U)
    (safe : (T : WithTop ℝ≥0) < τ ω)
    (ok : legal L T (positive (window T N)) ω)
    (init : ∀ i ∈ D, X (0,ω) i = f i)
    (eqn : Coordinates L T (window T N) τ X U ω)
    (ch : Dual.changes L (window T N) τ X U ω)
    (fin : (arrivals L (window T N) τ U ω).Finite) :
    SafeTrace L T N f X U ω := by
  have pos (r : ℝ≥0) (hr : (r : WithTop ℝ≥0) < τ ω) := (C.before ω r hr).1
  have dyn := eqn.positive_axis.dynamics safe ok pos (C.left ω) ch.positive_axis
  have init' : pack D (X (0,ω)) = pack D f := by
    funext j
    exact congrArg Real.toNNReal (init (coord j) (D.orderIsoOfFin rfl j).property)
  rw [init'] at dyn
  have loc := dyn.interlaces
  have fin' : (arrivals L (positive (window T N)) τ U ω).Finite := by
    rwa [arrivals_positive]
  have hf := taken_of_localization safe fin' (pre_positive safe pos (C.left ω))
  let A := points D (positive (window T N)) ω
  let B := points D (positive N) ω
  let accepted (S : Set (Mark D)) :=
    acceptedSet (scheme L) (T : ℝ) time S (sample D U ω)
  have up : accepted A ⊆ accepted B := fun _ hp => ⟨(window_points.mp hp.1).1,hp.2⟩
  have down : accepted B ⊆ accepted A :=
    fun _ hp => ⟨window_points.mpr ⟨hp.1,hp.2.2.1⟩,hp.2⟩
  refine ⟨?_,hf.subset down,fun r hr => pos r ((WithTop.coe_le_coe.mpr hr).trans_lt safe),
    fun r hr => C.left ω r hr.1 ((WithTop.coe_le_coe.mpr hr.2).trans safe.le)⟩
  exact ⟨loc.init,fun s p hp hs hsp hpt gap =>
    loc.before s p (window_points.mpr ⟨hp,hpt⟩) hs hsp hpt (fun q hq => gap q (up hq)),
    fun p hp => loc.jump p (down hp),fun s r hs hsr hrt gap =>
    loc.quiet s r hs hsr hrt (fun q hq => gap q (up hq))⟩

end SHEUnified.R3
