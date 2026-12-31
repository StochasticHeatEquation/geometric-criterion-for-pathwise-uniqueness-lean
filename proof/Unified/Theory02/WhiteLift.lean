import Unified.Theory02.WhiteTerminal
import Unified.CoupleWalsh
import Unified.Theory02.WhiteSpace

/- Transport the very same filtered white equation to a higher universe.
The kernel is chosen separately in each universe. -/
open Filter Set MeasureTheory ProbabilityTheory Unified SheTheorem
open SHEClosed.Actual.Slice
open scoped NNReal Topology

noncomputable section
namespace Unified.Theory02.WhiteTerminal
universe v
variable {γ : ℝ} {t : ℝ≥0} {μ : FiniteMeasure ℝ}

theorem lift_start {Ω : Type} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (h : Shift.WhiteStart W γ (fun _ => μ) X u) :
    ∃ (S : Type v) (_ : MeasurableSpace S) (Q : Measure S) (_ : IsProbabilityMeasure Q)
      (G : Filtration ℝ≥0 (inferInstance : MeasurableSpace S)) (_ : G.IsRightContinuous)
      (_ : G.IsComplete Q) (V : WhiteNoise Q G) (Y : Paths.Process S) (z : Paths.Field S),
      Shift.WhiteStart V γ (fun _ => μ) Y z ∧ ∀ s, Q.map (Y s) = P.map (X s) := by
  obtain ⟨S,l,Q,hQ,G,hr,hc,e,hp,ha,hi⟩ := lift_space.{v} W.future
  let V := Couple.liftWhite W hp ha hi
  refine ⟨S,inferInstance,Q,hQ,G,hr,hc,V,fun s => X s ∘ e,fun s => u s ∘ e,
    Couple.white_start_lift (V:=V) hp ha (fun _ => .refl _ _) h,?_⟩
  intro s
  rw [← Measure.map_map ((h.1.paths.adapted s).mono (F.le s) le_rfl) hp.measurable,hp.map_eq]

theorem identify_at (hγ : 1/2 ≤ γ ∧ γ < 1) (μ : FiniteMeasure ℝ) (p : Marginal)
    (h : GaussianAt γ μ t p) : p.toMeasure = Shift.whiteKernel.{v} hγ t μ := by
  obtain ⟨Ω,m,P,hP,F,hc,hr,W,X,u,hw,hx,_,he⟩ := h
  obtain ⟨S,l,Q,hQ,G,r,c,V,Y,z,hs,hm⟩ := lift_start.{v} (whiteStart hw hx)
  exact he.symm.trans ((hm t).symm.trans (Shift.white_from_state hs t))

theorem kernel_value (hγ : 1/2 ≤ γ ∧ γ < 1) (ht : 0 < t) (μ : FiniteMeasure ℝ) :
    Shift.whiteKernel.{0} hγ t μ = Shift.whiteKernel.{v} hγ t μ :=
  identify_at.{v} hγ μ (kernelLaw hγ t μ) ((gaussianAt_iff hγ ht).mpr rfl)

end Unified.Theory02.WhiteTerminal
