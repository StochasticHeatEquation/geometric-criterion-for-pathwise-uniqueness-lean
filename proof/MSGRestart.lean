import MSGPart
import MSGUnits

/- Fill the ordinary restart obligation of the archived ManyLog proof.
   Keep the very same first mask on the realized and averaged sides. -/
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

theorem restart (hl : l < W.J d i) (ht : t ∈ Icc (5/4:ℝ) (3/2)) :
    Nonempty (W.Restart d p i l t x) := by
  let s := (W.s₁ i t).toNNReal
  let e := (W.u i).toNNReal * (W.dur d i l).toNNReal
  let a := past p.X p.Y s
  let B := ball x (W.r i)
  obtain ⟨r⟩ := record (L:=p.input) (b:=p.coef) d.admissible p.upper p.lower s e
  have cut := r.cut
  have eq : s + e = (W.time d i l t).toNNReal := elapsed d W i l t hl ht
  rw [eq] at cut
  obtain ⟨sub,hsub,ip,ik,eqI⟩ := subincrement d W p i l t x cut
  choose o start inc coef value using fun ω =>
    ordinary_read d W p i l x r (a ω).2 (restrictGap B (a ω))
  let g := fun ω => ∫ z, kernel d W i x r.f (a ω,z) ∂r.ρ
  have same : W.observed p i t x o (W.dur d i l) (W.ht d i) =
      fun ω => g ω / W.massUnit α γ i := by
    funext ω
    unfold ManyLog.Windows.observed g
    by_cases hk : ω ∈ W.keep p i t x
    · have hk' : a ω ∈ retained α γ W i x := hk
      rw [indicator_of_mem hk,value]
      simp only [kernel,indicator_of_mem hk',intermediate,B]
    · have hk' : a ω ∉ retained α γ W i x := hk
      simp only [kernel,indicator_of_notMem hk,indicator_of_notMem hk',integral_zero,zero_div]
  refine ⟨⟨o,sub,?_,hsub.mono (fun _ h _ => h),?_,ip,?_⟩⟩
  · filter_upwards [restrict_at d W i x p t] with ω hω
    intro _
    refine ⟨start ω,?_,coef ω⟩
    rw [inc]
    exact congrArg (Local17.Physical.focus (W.u i) (powerIndex α γ) x) hω
  · rw [same]
    exact ik.div_const _
  · rw [same,integral_div]
    exact congrArg (fun z => z / W.massUnit α γ i) eqI

/-- All starts, centers, scales and admissible indices use the physical
    restart. There is no assumption on the second observation here. -/
theorem restarted : ManyLog.Restarted.{w} d W := by
  apply Eventually.of_forall
  intro i l hl p t ht x _
  exact restart d W p i l t x hl ht

end Unified.ManySamples
