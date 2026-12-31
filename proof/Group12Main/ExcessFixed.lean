import Group12Main.ExcessDynamics

/- Subtraction is performed on densities at fixed positive times.
   No continuity in time of the density field is used. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified Unified.Shift Unified.Resolve Unified.Local18 Unified.Local17.Physical
open SHEClosed.Actual.Regularity
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Increment
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X U Z : Paths.Process Ω} {μ δ ν : FM} {u v : Paths.Field Ω}
    {p : Parameters} {α γ : ℝ} {i : Option Stable.Index}


theorem sum_positive (hd : δ ≠ 0) (ν : FM) : ν + δ ≠ 0 := by
  intro h
  apply hd
  apply Subtype.ext
  have l : (δ : Measure ℝ) ≤ (ν + δ : FM).toMeasure :=
    fun E => show δ.toMeasure E ≤ ν.toMeasure E + δ.toMeasure E from le_add_self
  rw [h] at l
  exact le_antisymm l (fun _ => bot_le)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem fixed_difference (hx : Fixed X P) (hu : Fixed U P)
    (hs : ∀ᵐ ω ∂P, ∀ t, X t ω = U t ω + Z t ω) : Fixed Z P := by
  intro t ht
  obtain ⟨x,mx,hx'⟩ := hx t ht
  obtain ⟨y,my,hy'⟩ := hu t ht
  refine ⟨fun ω r => x ω r - y ω r,fun r => (mx r).sub (my r),?_⟩
  filter_upwards [hx',hy',hs] with ω ex ey es
  refine ⟨ex.1.sub ey.1,?_⟩
  let a := fun r => (x ω r : ℝ≥0∞)
  let b := fun r => (y ω r : ℝ≥0∞)
  let c := fun r => ((x ω r - y ω r : ℝ≥0) : ℝ≥0∞)
  have mb : Measurable b := by
    have := ey.1.measurable
    unfold b
    fun_prop
  have e : (U t ω).toMeasure + (Z t ω).toMeasure = volume.withDensity a := by
    change _ = Paths.densityMeasure (x ω)
    rw [← ex.2,es t]
    rfl
  have eb : (U t ω).toMeasure = volume.withDensity b := ey.2
  have he : b ≤ᵐ[volume] a := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite mb
    intro S hS _
    rw [← withDensity_apply _ hS,← withDensity_apply _ hS,← eb,← e,Measure.add_apply]
    exact le_self_add
  have ec : (U t ω).toMeasure + volume.withDensity c = volume.withDensity a := by
    rw [eb,← withDensity_add_left mb]
    apply withDensity_congr_ae
    filter_upwards [he] with r hr
    simp only [Pi.add_apply,b,c,ENNReal.coe_sub]
    exact add_tsub_cancel_of_le hr
  ext S hS
  apply (ENNReal.add_right_inj (measure_ne_top (U t ω).toMeasure S)).mp
  exact congrArg (fun q : Measure ℝ => q S) (e.trans ec.symm)

theorem ordered_fixed (nz : μ ≠ 0) (h : orderedWeak i γ P F μ X) : Fixed X P := by
  cases i with
  | none =>
    obtain ⟨W,w,hw⟩ := h
    exact (white_weak_heat nz hw).1.fixed
  | some e =>
    obtain ⟨D,w,hw⟩ := h
    exact (jump_weak_heat nz hw).1.fixed

theorem path_of_weak (h : Paths.WeakData P F α μ X u) (fixed : Fixed X P) :
    Paths.PathData P F α μ X u :=
  ⟨h.adapted,h.initial,h.cadlag,h.gaussian,h.predictable,h.leftDensity,fixed⟩

theorem data_of_pair (nz : ν ≠ 0) (nd : δ ≠ 0)
    (w : OrderedWeakPair.{v} i γ ν δ) :
    letI := w.m
    letI := w.pr
    ∀ u v : Paths.Field w.Ω,
      Paths.WeakData w.P w.F (orderedAlpha i) ν w.U u →
      Paths.WeakData w.P w.F (orderedAlpha i) δ w.Z v →
      Paths.PathData w.P w.F (orderedAlpha i) ν w.U u ∧
        Paths.PathData w.P w.F (orderedAlpha i) δ w.Z v := by
  letI := w.m
  letI := w.pr
  letI := w.ic
  letI := w.rc
  intro u v hu hv
  have lo := (w.lower.resolve_right (fun h => nz h.1)).2
  have fixed := ordered_fixed nz lo
  exact ⟨path_of_weak hu fixed,path_of_weak hv
    (fixed_difference (ordered_fixed (sum_positive nd ν) w.upper) fixed w.split)⟩

end SHEUnified.Group12.Increment
end
#print axioms SHEUnified.Group12.Increment.data_of_pair
