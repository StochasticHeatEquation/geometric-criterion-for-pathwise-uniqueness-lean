import Unified.L15Boundary.CutEvent

/-! Transfer the actual elapsed-time event to the pair estimate. -/

open MeasureTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified.PairFive.Repair
universe u w

variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a β K A B D c C h : ℝ}
    (d : Trial P F q H a K A h)

def Trial.label (D : ℝ) (hq : 2 < q) (hk : 0 < K) (hh : 0 < h)
    (me : MeasurableSet (d.success c C)) :
    FarPair.Label P F q H a K (cap D A (terminalCost c H)) c h where
  t := d.t
  x := d.x
  tx := d.tx
  J := d.J
  rad := by
    intro r hr z hz
    obtain ⟨s,hs,start,J⟩ := d.step r hr
    rw [J] at hz
    change |z-d.x| < K * s^(1/q) at hz
    have exp : 0 ≤ 1/q := div_nonneg zero_le_one (by linarith)
    have hs' : s ≤ h + (r:ℝ) - d.t := by linarith
    exact hz.trans_le (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hs.le hs' exp) hk.le)
  w := d.w
  wm := d.wm.mono (F.mono (tsub_le_self ..)) le_rfl
  wb := d.wb
  I := d.hit c C
  im := measurable_const.indicator me
  ib := ae_of_all _ (d.hit_binary c C)
  M := d.M
  mart := d.mart
  mn := d.mn
  start := by
    filter_upwards [d.exitBound] with z hz
    exact hz.trans (mul_le_mul_of_nonneg_right (cap_bounds D A (terminalCost c H)).2.2.1
      (Real.rpow_nonneg hh.le _))
  mass := d.mass
  dom := d.dom
  success := fun _ hr => ae_of_all _ (fun _ hi => d.low hr hi)
  X := d.X
  xm := d.xm
  xn := d.xn
  loc := d.loc
  endpoint := d.endpoint
  bound := d.bound

/-- Supplied schedule and killed tests without the success probability,
which follows from the terminal mass. -/
def Trial.KilledAt (Ξ : Type w) : Prop :=
  ∃ (_ : MeasurableSpace Ξ) (Q : Measure Ξ) (_ : IsProbabilityMeasure Q)
    (W : ℝ≥0 → Ξ → ℝ) (μ : ℝ≥0 → Ω → FiniteMeasure ℝ),
    FarPair.Schedule Ξ Q W d.t d.x d.J ∧
    (∀ r ∈ Icc d.t 2, ∀ᵐ z ∂P, (μ r z : Measure ℝ) (d.J r)ᶜ = 0) ∧
    (∀ r ∈ Icc d.t 2, ∀ᵐ z ∂P, d.mass r z = (μ r z : Measure ℝ).real univ) ∧
    (∀ v ∈ Icc d.t 2, ∀ r ∈ Icc d.t v, ∀ᵐ z ∂P,
      d.X v r z = ∫ y, FarPair.survival Q W d.J r v y ∂(μ r z : Measure ℝ))

theorem Trial.supplied (D : ℝ) (hq : 2 < q) (hk : 0 < K) (hh : 0 < h)
    (hc : 0 < c) (hH : 0 < H) (me : MeasurableSet (d.success c C))
    (killed : ∃ Ξ : Type w, d.KilledAt Ξ) :
    FarPair.Supplied.{w,u} (d.label D hq hk hh me) := by
  obtain ⟨Ξ,mΞ,Q,ip,W,μ,sc,sup,ma,mp⟩ := killed
  refine ⟨Ξ,mΞ,Q,ip,W,μ,sc,sup,ma,mp,?_⟩
  have bounds := cap_bounds D A (terminalCost c H)
  have hn := mul_nonneg bounds.1.le (Real.rpow_nonneg hh.le a)
  have mi : Measurable (d.hit c C) := measurable_const.indicator me
  apply (real_success_iff (F.le d.t) mi (label_indicator (d.label D hq hk hh me)) hn).mpr
  filter_upwards [d.conditional hc hH hh me,d.exitBound] with z prob start
  refine (prob.trans (mul_le_mul_of_nonneg_left start (terminalCost_pos hc H).le)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right bounds.2.2.2 (Real.rpow_nonneg hh.le _)

end SHEUnified.PairFive.Repair
