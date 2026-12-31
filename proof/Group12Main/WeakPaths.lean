import Group12Main.WeakOrder

/- The gap field is derived from the two predictable left densities.
   It need not be continuous in time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {X U Z : Paths.Process Ω} {μ δ ν : FM}
    {x u v : Paths.Field Ω} {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}

theorem density_difference {w u : ℝ → ℝ≥0} (hu : Measurable u) {X U Z : FM}
    (hw : X.toMeasure = Paths.densityMeasure w)
    (he : U.toMeasure = Paths.densityMeasure u) (split : X = U + Z) :
    Z.toMeasure = Paths.densityMeasure (fun y => w y - u y) := by
  let a := fun r => (w r : ℝ≥0∞)
  let b := fun r => (u r : ℝ≥0∞)
  let c := fun r => ((w r - u r : ℝ≥0) : ℝ≥0∞)
  have mb : Measurable b := by unfold b; fun_prop
  have e : U.toMeasure + Z.toMeasure = volume.withDensity a := by
    rw [split,FiniteMeasure.toMeasure_add] at hw
    exact hw
  have eb : U.toMeasure = volume.withDensity b := he
  have le : b ≤ᵐ[volume] a := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite mb
    intro S hS _
    rw [← withDensity_apply _ hS,← withDensity_apply _ hS,← eb,← e,Measure.add_apply]
    exact le_self_add
  have ec : U.toMeasure + volume.withDensity c = volume.withDensity a := by
    rw [eb,← withDensity_add_left mb]
    apply withDensity_congr_ae
    filter_upwards [le] with r hr
    simp only [Pi.add_apply,b,c,ENNReal.coe_sub]
    exact add_tsub_cancel_of_le hr
  ext S hS
  apply (ENNReal.add_right_inj (measure_ne_top U.toMeasure S)).mp
  exact congrArg (fun q : Measure ℝ => q S) (e.trans ec.symm)

theorem cancel_left_fm (b : FM) {z d : FM} (h : b + z = b + d) : z = d := by
  apply Subtype.ext
  ext S hS
  apply (ENNReal.add_right_inj (measure_ne_top b.toMeasure S)).mp
  exact congrArg (fun q : FM => q.toMeasure S) h

def gap (x u : Paths.Field Ω) : Paths.Field Ω := fun t ω y => x t ω y - u t ω y

theorem gap_paths (hx : RandomPaths P F α (fun _ => ν + δ) X x)
    (hu : RandomPaths P F α (fun _ => ν) U u)
    (hz : Adapted F Z) (hs : ∀ᵐ ω ∂P, ∀ t, X t ω = U t ω + Z t ω) :
    Paths.WeakData P F α δ Z (gap x u) := by
  refine ⟨hz,?_,?_,?_,?_,?_⟩
  · filter_upwards [hx.initial,hu.initial,hs] with ω ex eu es
    exact cancel_left_fm ν (by rw [← eu,← es,ex,eu])
  · filter_upwards [hx.cadlag,hu.cadlag,hs] with ω ex eu es using
      cadlag_difference ex eu es
  · intro ha
    filter_upwards [hx.gaussian ha,hu.gaussian ha,hs] with ω ex eu es using
      continuous_difference ex eu es
  · exact hx.predictable.sub hu.predictable
  · have pred : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2) :=
      Measurable.mono hu.predictable (MeasurableSpace.prod_mono
        (predictable_le_ambient F) le_rfl) le_rfl
    have time : ∀ᵐ t ∂volume.restrict (Ioi (0:ℝ)), 0 < t := ae_restrict_mem measurableSet_Ioi
    unfold Paths.RepresentsLeft
    filter_upwards [hx.leftDensity,hu.leftDensity,Measure.quasiMeasurePreserving_fst.ae hs,
      Measure.quasiMeasurePreserving_fst.ae hx.cadlag,Measure.quasiMeasurePreserving_fst.ae hu.cadlag,
      Measure.quasiMeasurePreserving_snd.ae time] with q ex eu es xc uc ht
    have mp : Measurable (u q.2.toNNReal q.1) :=
      pred.comp ((measurable_const (a := (q.2.toNNReal,q.1))).prodMk measurable_id)
    exact density_difference mp ex eu (left_split xc uc es (Real.toNNReal_pos.mpr ht))

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem marginal_dynamics (nz : μ ≠ 0) (weak : orderedWeak i γ P F μ X) :
    ∃ (p : Parameters) (x : Paths.Field Ω),
      p.a = orderedAlpha i ∧ p.j = orderedAlpha i * γ ∧ Evolution p P F (fun _ => μ) X x := by
  cases i with
  | none =>
    obtain ⟨W,y,hy⟩ := weak
    exact ⟨_,y,rfl,rfl,white_evolution (white_start_iff.mp ((gaussian_iff nz).mpr hy)).2⟩
  | some e =>
    obtain ⟨D,y,hy⟩ := weak
    exact ⟨_,y,rfl,rfl,jump_evolution (jump_start_iff.mp ((stable_iff nz).mpr hy)).2⟩

end SHEUnified.Group12.Increment
end
#print axioms SHEUnified.Group12.Increment.density_difference
#print axioms SHEUnified.Group12.Increment.gap_paths
#print axioms SHEUnified.Group12.Increment.marginal_dynamics
