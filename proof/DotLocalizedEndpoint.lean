import DotLocalizedCut

/-! Split the full loss and transport the unclipped observable. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

def Test.plus (u v : Test) : Test where
  fn x := u.fn x + v.fn x
  meas := u.meas.add v.meas
  nn x := add_nonneg (u.nn x) (v.nn x)
  mono h := add_le_add (u.mono h) (v.mono h)

def whole (i o e : Test) : Test := (i.plus o).plus e

def inc (g : Test) (p : States) : ℝ := g.fn p.2 - g.fn p.1

theorem outer_subtest (i o e : Test) : Subtest (whole i o e) o := by
  intro x y h
  change o.fn y-o.fn x ≤ i.fn y + o.fn y + e.fn y - (i.fn x + o.fn x + e.fn x)
  linarith only [i.mono h,e.mono h]

theorem endpoint_pay (i o e : Test) {x y : State} (ord : Along x y) :
    (whole i o e).price x - (whole i o e).price y ≤
      (payment (whole i o e) i).fn (x,y) + (payment (whole i o e) o).fn (x,y) +
        (whole i o e).price x * inc e (x,y) := by
  let g := whole i o e
  have h := remove_penalty (g.fn x) (i.fn y-i.fn x) (o.fn y-o.fn x) (e.fn y-e.fn x)
    (sub_nonneg.mpr (i.mono ord)) (sub_nonneg.mpr (o.mono ord)) (sub_nonneg.mpr (e.mono ord))
  have hs : (i.fn y-i.fn x)+(o.fn y-o.fn x)+(e.fn y-e.fn x) = g.fn y-g.fn x := by
    simp only [g,whole,Test.plus]
    ring
  have he : Real.exp (-g.fn x) * loss (g.fn y-g.fn x) = g.price x-g.price y := by
    unfold loss Test.price
    rw [mul_sub,mul_one,← Real.exp_add,show -g.fn x + -(g.fn y-g.fn x) = -g.fn y by ring]
  rw [hs,he] at h
  rw [payment_eq _ _ ord,payment_eq _ _ ord]
  exact h

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

theorem Flow.decomp (h : Flow ρ f) (i o e : Test) {p : States}
    (ord : Along p.1 p.2) {s : ℝ≥0} {b : ℝ}
    (hp : Assoc ρ f s p (inc e) (b * amount univ p)) :
    lap ρ f s (whole i o e) p.1 - lap ρ f s (whole i o e) p.2 ≤
      valAt ρ f s (payment (whole i o e) i) p +
        valAt ρ f s (payment (whole i o e) o) p +
        b * (lap ρ f s (whole i o e) p.1 * amount univ p) := by
  let g := whole i o e
  obtain ⟨ip,ep⟩ := hp g.price g.meas_price g.range_price (fun _ _ => g.rev)
  have i1 := (lower g).int (P:=ρ) (states_meas h.meas (p.1,p.1) s)
  have i2 := (lower g).int (P:=ρ) (states_meas h.meas (p.2,p.2) s)
  have i3 := (payment g i).int (P:=ρ) (states_meas h.meas p s)
  have i4 := (payment g o).int (P:=ρ) (states_meas h.meas p s)
  have he : (∫ w, g.price (states f p s w).1 * inc e (states f p s w) ∂ρ) ≤
      b * (lap ρ f s g p.1 * amount univ p) := by
    refine ep.trans_eq ?_
    change b * amount univ p * lap ρ f s g p.1 = _
    ring
  refine le_trans ?_ (add_le_add le_rfl he)
  have i34 : Integrable (fun w => (payment g i).fn (states f p s w) +
      (payment g o).fn (states f p s w)) ρ := i3.add i4
  unfold lap valAt
  rw [← integral_sub i1 i2,← integral_add i3 i4,← integral_add i34 ip]
  apply integral_mono_ae (i1.sub i2) ((i3.add i4).add ip)
  filter_upwards [h.ordered p.1 p.2 ord] with w hw
  exact endpoint_pay i o e (hw s)

theorem Flow.finalLayer (h : Flow ρ f) (g v : Test) {p : States}
    (ord : Along p.1 p.2) {s : ℝ≥0} {b : ℝ}
    (hv : Assoc ρ f s p (inc v) (b * amount univ p)) :
    valAt ρ f s (payment g v) p ≤ b * (lap ρ f s g p.1 * amount univ p) := by
  obtain ⟨iv,ev⟩ := hv g.price g.meas_price g.range_price (fun _ _ => g.rev)
  refine le_trans ?_ (ev.trans_eq ?_)
  · apply integral_mono_ae ((payment g v).int (states_meas h.meas p s)) iv
    filter_upwards [h.ordered p.1 p.2 ord] with w hw
    let y := states f p s w
    have hy : Along y.1 y.2 := hw s
    change (payment g v).fn (y.1,y.2) ≤ g.price y.1 * (v.fn y.2 - v.fn y.1)
    rw [payment_eq g v hy]
    exact mul_le_mul_of_nonneg_left (loss_le _) (g.range_price _).1
  · change b * amount univ p * lap ρ f s g p.1 = _
    ring

omit [IsProbabilityMeasure ρ] in
/-- Equality with the physical, unclipped payoff. No assumption of
boundedness of the unclipped payoff off the ordered support. -/
theorem Flow.physical (h : Flow ρ f) (g v : Test) {p : States}
    (ord : Along p.1 p.2) {s : ℝ≥0} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → States} (hm : Measurable X)
    (he : P.map X = ρ.map (states f p s)) :
    valAt ρ f s (payment g v) p =
      ∫ w, g.price (X w).1 * loss (inc v (X w)) ∂P := by
  let G := fun y : States => g.price y.1 * loss (inc v y)
  have mg : Measurable G := (g.meas_price.comp measurable_fst).mul
    (measurable_const.sub ((v.meas.comp measurable_snd).sub
      (v.meas.comp measurable_fst)).neg.exp)
  calc
    _ = ∫ w, G (states f p s w) ∂ρ := by
      apply integral_congr_ae
      filter_upwards [h.ordered p.1 p.2 ord] with w hw
      exact payment_eq g v (hw s)
    _ = ∫ y, G y ∂ρ.map (states f p s) :=
      (integral_map (states_meas h.meas p s).aemeasurable mg.aestronglyMeasurable).symm
    _ = _ := by
      rw [← he]
      exact integral_map hm.aemeasurable mg.aestronglyMeasurable

end DotIntegrals.Localized
end
