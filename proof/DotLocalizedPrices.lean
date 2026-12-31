import DotLocalizedFlow
import DotLocalizedConditional

/-! Laplace functionals of pairs. Exterior loss is clipped off the
support of the ordered law so that all observables are in [0,1]. -/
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

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

def Along (x y : State) : Prop := x.toMeasure ≤ y.toMeasure

structure Test where
  fn : State → ℝ
  meas : Measurable fn
  nn : ∀ x, 0 ≤ fn x
  mono : ∀ {x y}, Along x y → fn x ≤ fn y

def Test.price (g : Test) (x : State) := Real.exp (-g.fn x)

theorem Test.meas_price (g : Test) : Measurable g.price := g.meas.neg.exp

theorem Test.range_price (g : Test) (x : State) : g.price x ∈ Icc (0:ℝ) 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (g.nn x))⟩

theorem Test.rev (g : Test) {x y} (h : Along x y) : g.price y ≤ g.price x :=
  Real.exp_le_exp.mpr (neg_le_neg (g.mono h))

structure Probe where
  fn : States → ℝ
  meas : Measurable fn
  bounds : ∀ z, fn z ∈ Icc (0:ℝ) 1

def lower (g : Test) : Probe :=
  ⟨fun z => g.price z.1,g.meas_price.comp measurable_fst,fun z => g.range_price z.1⟩

def payment (g v : Test) : Probe where
  fn z := g.price z.1 * loss (max 0 (v.fn z.2-v.fn z.1))
  meas := by
    have h : Measurable (fun z : States => max 0 (v.fn z.2-v.fn z.1)) :=
      measurable_const.max ((v.meas.comp measurable_snd).sub (v.meas.comp measurable_fst))
    exact (g.meas_price.comp measurable_fst).mul (measurable_const.sub h.neg.exp)
  bounds z := by
    have a := g.range_price z.1
    have b : 0 ≤ loss (max 0 (v.fn z.2-v.fn z.1)) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (le_max_left _ _)))
    have c : loss (max 0 (v.fn z.2-v.fn z.1)) ≤ 1 :=
      sub_le_self _ (Real.exp_pos _).le
    exact ⟨mul_nonneg a.1 b, (mul_le_mul a.2 c b zero_le_one).trans_eq (one_mul _)⟩

theorem payment_eq (g v : Test) {x y : State} (h : Along x y) :
    (payment g v).fn (x,y) = g.price x * loss (v.fn y - v.fn x) := by
  change g.price x * loss (max 0 (v.fn y-v.fn x)) = _
  rw [max_eq_right (sub_nonneg.mpr (v.mono h))]

theorem Probe.int (B : Probe) {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {X : Ω → States} (hm : Measurable X) :
    Integrable (fun ω => B.fn (X ω)) P := by
  refine (integrable_const (1:ℝ)).mono' (B.meas.comp hm).aestronglyMeasurable ?_
  filter_upwards with ω
  exact (show ‖B.fn (X ω)‖ ≤ 1 by
    rw [Real.norm_eq_abs,abs_of_nonneg (B.bounds _).1]
    exact (B.bounds _).2)

def valAt (ρ : Measure E) (f : Reader E) (t : ℝ≥0) (B : Probe) (p : States) :=
  ∫ w, B.fn (states f p t w) ∂ρ

def conditional (h : Flow ρ f) (t : ℝ≥0) (B : Probe) : Probe where
  fn := valAt ρ f t B
  meas := ((B.meas.comp (advance_meas h.meas t)).stronglyMeasurable.integral_prod_right'
    (ν:=ρ)).measurable
  bounds z := by
    refine ⟨integral_nonneg (fun _ => (B.bounds _).1),?_⟩
    have hh := integral_mono (B.int (P:=ρ) (states_meas h.meas z t))
      (integrable_const (1:ℝ)) (fun _ => (B.bounds _).2)
    simp only [integral_const,probReal_univ,one_smul] at hh
    exact hh

theorem Flow.split (h : Flow ρ f) (r t : ℝ≥0) (B : Probe) (z : States) :
    valAt ρ f (r+t) B z =
      ∫ w, valAt ρ f t B (states f z r w) ∂ρ := by
  let P := ρ.map (states f z r)
  have hp : IsProbabilityMeasure P :=
    (Measure.isProbabilityMeasure_map_iff (states_meas h.meas z r).aemeasurable).mpr inferInstance
  have hi := B.int (P:=P.prod ρ) (advance_meas h.meas t)
  calc
    _ = ∫ p, B.fn p ∂ρ.map (states f z (r+t)) :=
      (integral_map (states_meas h.meas z (r+t)).aemeasurable B.meas.aestronglyMeasurable).symm
    _ = ∫ a, B.fn (advance f t a) ∂P.prod ρ := by
      rw [h.joint z r t,integral_map (advance_meas h.meas t).aemeasurable
        B.meas.aestronglyMeasurable]
    _ = ∫ p, (conditional h t B).fn p ∂P := integral_prod _ hi
    _ = _ := integral_map (states_meas h.meas z r).aemeasurable
      (conditional h t B).meas.aestronglyMeasurable

def lap (ρ : Measure E) (f : Reader E) (t : ℝ≥0) (g : Test) (x : State) :=
  valAt ρ f t (lower g) (x,x)

theorem Flow.lap_meas (h : Flow ρ f) (t : ℝ≥0) (g : Test) :
    Measurable (lap ρ f t g) :=
  (conditional h t (lower g)).meas.comp (measurable_id.prodMk measurable_id)

theorem Flow.lap_bounds (h : Flow ρ f) (t : ℝ≥0) (g : Test) (x : State) :
    lap ρ f t g x ∈ Icc (0:ℝ) 1 := (conditional h t (lower g)).bounds (x,x)

theorem Flow.lap_rev (h : Flow ρ f) (t : ℝ≥0) (g : Test) {x y : State} (ord : Along x y) :
    lap ρ f t g y ≤ lap ρ f t g x := by
  apply integral_mono_ae ((lower g).int (states_meas h.meas (y,y) t))
    ((lower g).int (states_meas h.meas (x,x) t))
  filter_upwards [h.ordered x y ord] with w hw
  exact g.rev (hw t)

theorem Flow.lap_split (h : Flow ρ f) (r t : ℝ≥0) (g : Test) (z : States) :
    lap ρ f (r+t) g z.1 =
      ∫ w, lap ρ f t g (states f z r w).1 ∂ρ :=
  h.split r t (lower g) z

end DotIntegrals.Localized
end
