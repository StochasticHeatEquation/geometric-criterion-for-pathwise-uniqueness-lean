import MSGKernel
import L36Ordinary

/- Realize the scaled observation on the original driver, for every
   deterministic start and increment. Zero increments are included. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}
variable (d : ManyLog.Data α γ) (W : ManyLog.Windows) (p : ManyLog.Pair.{w} α γ)
    (i l : ℕ) (t x : ℝ)

open Local18.Focus (focus)

theorem ordinary_read {s : ℝ≥0}
    (r : Record p.input p.coef γ p.X p.Y s
      ((W.u i).toNNReal * (W.dur d i l).toNNReal))
    (μ ν : State) :
    ∃ o : ManyLog.Ordinary.{w} α γ,
      o.base = Local17.Physical.focus (W.u i) (powerIndex α γ) x μ ∧
      o.inc = Local17.Physical.focus (W.u i) (powerIndex α γ) x ν ∧
      o.realizes (p.coef.ξ / (W.u i)^powerIndex α γ) (G23.Sampling.zoom (W.u i) x p.coef.A) ∧
      o.secondObs W (W.dur d i l) (W.ht d i) =
        (∫ z, pay d W i x (r.f (μ+ν,z),r.f (μ,z)) ∂r.ρ) / W.massUnit α γ i := by
  obtain ⟨X,v,hX,ex⟩ := r.solve (μ+ν)
  obtain ⟨Y,v',hY,ey⟩ := r.solve μ
  have hu := W.u_pos i
  let hT := Real.toNNReal_pos.mpr hu
  let k := powerIndex α γ
  let b := Dilation.params p.coef hT k x
  let L := Dilation.driver p.input hT x
  obtain ⟨hξ,hA,hupper,hlower⟩ := Dilation.pair (d:=p.input) (b:=p.coef) hu x hX hY
  let o : ManyLog.Ordinary.{w} α γ :=
    { Ω := p.Ω, P := p.P, F := Local17.Zoom.changed p.F hT, input := L, coef := b,
      base := focus (W.u i) k x μ, inc := focus (W.u i) k x ν,
      X := scaledPath (W.u i) k x X, Y := scaledPath (W.u i) k x Y,
      x := Local17.Zoom.field (W.u i).toNNReal k x v,
      y := Local17.Zoom.field (W.u i).toNNReal k x v',
      upper := hupper, lower := hlower,
      order := (ManyLog.Ordinary.strong_order b d.admissible hupper hlower).mono
        (fun _ h z _ => h z) }
  refine ⟨o, (Dilation.focus_ident _ _ _ _).symm,
    (Dilation.focus_ident _ _ _ _).symm,⟨hξ,hA⟩,?_⟩
  rw [ToMany.second_eq]
  change secondObs p.P (scaledPath (W.u i) k x X) (scaledPath (W.u i) k x Y)
    (W.dur d i l).toNNReal W.R W.C₁ (W.ht d i) = _
  rw [second_units hu]
  have hw : W.ht d i * weight (W.u i) k = W.η d i :=
    div_mul_cancel₀ _ (W.mass_pos α γ i).ne'
  rw [hw]
  refine congrArg (fun z => z / W.massUnit α γ i) ?_
  let q := fun z : r.D => pay d W i x (r.f (μ+ν,z),r.f (μ,z))
  have mq : Measurable q := (measurable_pay d W i x).comp
    ((r.cut.read.comp measurable_prodMk_left).prodMk (r.cut.read.comp measurable_prodMk_left))
  have eq : (∫ z, q z ∂r.ρ) = ∫ ω, q (r.T ω) ∂p.P := by
    rw [← r.hp.map_eq]
    exact integral_map r.hp.measurable.aemeasurable mq.aestronglyMeasurable
  refine Eq.trans ?_ eq.symm
  let j := (W.u i).toNNReal * (W.dur d i l).toNNReal
  have mg : MeasurableSet (Y j ⁻¹' accept d W i x) :=
    ((ManyLog.Ordinary.weak hY).adapted j).mono (p.F.le _) le_rfl (measurable_accept d W i x)
  have hr : W.R/4 * Real.sqrt (W.u i) = W.R*W.r i/4 := by
    unfold ManyLog.Windows.r
    ring
  unfold secondPhysical
  rw [hr]
  change (∫ ω in Y j ⁻¹' accept d W i x, Z X Y j (ball x (W.R*W.r i/4)) ω ∂p.P) = _
  rw [← integral_indicator mg]
  apply integral_congr_ae
  filter_upwards with ω
  have ex' : r.f (μ+ν,r.T ω) = X j ω := (ex ω).symm
  have ey' : r.f (μ,r.T ω) = Y j ω := (ey ω).symm
  unfold q
  rw [ex',ey']
  by_cases h : Y j ω ∈ accept d W i x <;> simp [h,pay,Z]

end Unified.ManySamples
