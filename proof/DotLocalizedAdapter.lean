import DotLocalizedLimit

/-! Adapt the original estimates to the conditional proof. The mass martingale supplies integrability. -/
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
  {f : Reader E} {a : ℝ} {P : Fixed a → Measure E} {F : Fixed a → Reader E} {d : Data}

theorem Flow.indicator_int (h : Flow ρ f) (heat : MeanHeat ρ f)
    {s : ℝ≥0} (hs : 0 < s) {p : States} (ord : Along p.1 p.2)
    {B : Set ℝ} (hb : MeasurableSet B)
    {W : State → ℝ} (mw : Measurable W) (hw : ∀ x, W x ∈ Icc (0:ℝ) 1) :
    Integrable (fun w => W (states f p s w).1 * amount B (states f p s w)) ρ := by
  have hm := states_meas h.meas p s
  have mm : Measurable (fun x : State => x.toMeasure) := measurable_subtypeVal
  have hv : Measurable (fun x : State => x.toMeasure.real B) :=
    ((Measure.measurable_coe hb).comp mm).ennreal_toReal
  have mg := (mw.comp hm.fst).mul ((hv.comp hm.snd).sub (hv.comp hm.fst))
  refine (heat p.2 s hs).1.mono' mg.aestronglyMeasurable ?_
  filter_upwards [h.ordered p.1 p.2 ord] with w hy
  let z := states f p s w
  have hn : 0 ≤ amount B z := amount_nn (p:=z) (hy s) B
  have hle : amount B z ≤ z.2.toMeasure.real univ :=
    (sub_le_self _ measureReal_nonneg).trans (measureReal_mono (subset_univ _))
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hw _).1 hn)]
  exact ((mul_le_mul_of_nonneg_right (hw z.1).2 hn).trans_eq (one_mul _)).trans hle

/-- No integrability, restart, Gaussian tail, chord cost or uniform
finite-family error is included in these input estimates. -/
structure Predecessors (d : Data) (P : Fixed a → Measure E) (F : Fixed a → Reader E) : Prop where
  short : LocalShort (regularLimit a) P F d.K d.a
  weighted : ∀ b s, 0 < s → ∀ p : States, Along p.1 p.2 →
    ∀ B : Set ℝ, MeasurableSet B → ∀ W : State → ℝ, Measurable W →
    (∀ x, W x ∈ Icc (0:ℝ) 1) → (∀ x y, Along x y → W y ≤ W x) →
    (∫ w, W (states (F b) p s w).1 * amount B (states (F b) p s w) ∂P b) ≤
      (∫ x, heatOn s B x ∂gap p) * (∫ w, W (states (F b) p s w).1 ∂P b)
  convex : ∀ n t R ε, 8 ≤ R → 0 < ε → ConvexTest (P n) (F n) t R ε
  lower : ∀ (t : Query) (R : ℝ), 8 ≤ R → ∀ᶠ b in regularLimit a,
    ∀ μ, avg d.H μ ≤ d.C →
    Real.exp (-budget d.U d.B d.H R) ≤ lap (P b) (F b) t.v (t.big R) μ
  upper : ∀ b (t : Query) (A : ℝ), 1 ≤ A → ∀ π : ProbabilityMeasure ℝ,
    Integrable (fun y : ℝ => y^2) (π : Measure ℝ) →
    (∫ y, y^2 ∂(π : Measure ℝ)) ≤ 1 →
    lap (P b) (F b) t.v t.unit (A.toNNReal • π.toFiniteMeasure) ≤
      d.D * Real.exp (-(d.c * A^(1-d.γ))) + Real.exp (-(2*d.c*A/t.η))

theorem lower_of_window {R L : ℝ} {t : Query}
    (h : ∀ b : Fixed a, b.ξ ≤ t.η → Icc (-(R+L)) (R+L) ⊆ b.A →
      ∀ μ, avg d.H μ ≤ d.C →
      Real.exp (-budget d.U d.B d.H R) ≤ lap (P b) (F b) t.v (t.big R) μ) :
    ∀ᶠ b in regularLimit a, ∀ μ, avg d.H μ ≤ d.C →
      Real.exp (-budget d.U d.B d.H R) ≤ lap (P b) (F b) t.v (t.big R) μ := by
  filter_upwards [regular_small t.pos (R+L)] with b hb
  exact h b hb.1 hb.2

theorem Predecessors.inputs [∀ b, IsProbabilityMeasure (P b)]
    (h : Predecessors d P F) (flow : ∀ b, Flow (P b) (F b))
    (heat : ∀ b, MeanHeat (P b) (F b)) :
    Inputs d (regularLimit a) P F := by
  refine ⟨h.short,?_,h.convex,h.lower,?_⟩
  · intro b s hs p ord B hb W mw hw hw'
    exact ⟨(flow b).indicator_int (heat b) hs ord hb mw hw,h.weighted b s hs p ord B hb W mw hw hw'⟩
  · intro b t A ha π hi he
    have hp := d.hc
    have hn : 0 ≤ 2*d.c*A := mul_nonneg (by positivity) (zero_le_one.trans ha)
    have ht : 2*d.c*A ≤ 2*d.c*A/t.η := by
      rw [le_div_iff₀ t.pos]
      exact (mul_le_mul_of_nonneg_left t.le hn).trans_eq (mul_one _)
    exact (h.upper b t A ha π hi he).trans
      (add_le_add le_rfl (Real.exp_le_exp.mpr (neg_le_neg ht)))

end DotIntegrals.Localized
end
