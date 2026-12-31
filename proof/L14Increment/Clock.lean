import L14Increment.Limit
import L14Term.GapL1
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}


open Local17.Physical L14Amplitude

theorem Band.inc_mul (J : Band a k α) (c A B z : ℝ) :
    J.inc (c*A) (c*B) z = c * J.inc A B z := by
  by_cases h : c = 0
  · simp [h,Band.inc]
  have e : share α (c*A) (c*B) = share α A B := by
    unfold share
    rw [mul_div_mul_left _ _ h]
  unfold Band.inc Band.shift
  rw [e]
  ring

variable {E : Type*} [MeasurableSpace E]

theorem Band.gap_meas (J : Band a k α) {v w : E → ℝ} (mv : Measurable v) (mw : Measurable w) :
    Measurable (fun z => J.gapExponent (v z) (w z)) := by
  have p : Measurable (fun z : E × ℝ => J.shift (v z.1) (w z.1) z.2) :=
    relabel_meas _ _ _ (((mw.div mv).pow_const α).comp measurable_fst) measurable_snd
  have h : Measurable (fun z : E × ℝ => psi (J.inc (v z.1) (w z.1) z.2)) := by
    have := J.layer.borel
    unfold psi Band.inc
    fun_prop
  exact (h.stronglyMeasurable.integral_prod_right' (ν:=J.measure)).measurable

def clock (i : Option Stable.Index) (γ : ℝ) (n : ℕ) (c y : ℝ) (x u : ℝ≥0) :=
  (row i n).gapExponent (c * amp (orderedAlpha i) γ (n+2) y x)
    (c * amp (orderedAlpha i) γ (n+2) y u)

theorem clock_meas (i : Option Stable.Index) (γ : ℝ) (n : ℕ) {c y : E → ℝ} {x u : E → ℝ≥0}
    (mc : Measurable c) (my : Measurable y) (mx : Measurable x) (mu : Measurable u) :
    Measurable (fun z => clock i γ n (c z) (y z) (x z) (u z)) :=
  (row i n).gap_meas (mc.mul (Limit.clip_meas _ _ _ my mx)) (mc.mul (Limit.clip_meas _ _ _ my mu))

theorem clock_bound (i : Option Stable.Index) (hg : 1/orderedAlpha i ≤ γ ∧ γ < 1)
    (n : ℕ) {c C : ℝ} (hc : c ∈ Icc 0 C) (y : ℝ) {x u : ℝ≥0} (l : u ≤ x) :
    clock i γ n c y x u ∈ Icc 0 (C^orderedAlpha i * mass x) := by
  have p := zero_lt_one.trans (alpha_range i).1
  have pg := (one_div_pos.mpr p).trans_le hg.1
  have le := mul_le_mul_of_nonneg_left (amp_mono (orderedAlpha i) pg.le (k:=n+2) y l) hc.1
  have h := gap_bound i n (mul_nonneg hc.1 ENNReal.toReal_nonneg) le
  rw [Real.mul_rpow hc.1 (show 0 ≤ amp (orderedAlpha i) γ (n+2) y x from ENNReal.toReal_nonneg)] at h
  have e := value_bounds (alpha_range i) hg n y x
  exact ⟨h.1,h.2.trans (mul_le_mul (Real.rpow_le_rpow hc.1 hc.2 p.le) e.2 e.1
    (Real.rpow_nonneg (hc.1.trans hc.2) _))⟩

theorem clock_limit (i : Option Stable.Index) (hg : 0 < γ) {w v : ℕ → ℝ≥0} {x u : ℝ≥0}
    (hw : Tendsto (fun n => (w n:ℝ)) atTop (𝓝 (x:ℝ)))
    (hv : Tendsto (fun n => (v n:ℝ)) atTop (𝓝 (u:ℝ)))
    (l : ∀ n, v n ≤ w n) {c : ℝ} (hc : 0 ≤ c) (y : ℝ) :
    Tendsto (fun n => clock i γ n c y (w n) (v n)) atTop
      (𝓝 (c^orderedAlpha i * ((x:ℝ)^(orderedAlpha i * γ) - (u:ℝ)^(orderedAlpha i * γ)))) := by
  rw [mul_sub,mul_comm (orderedAlpha i) γ,Real.rpow_mul (show 0 ≤ (x:ℝ) from x.property),
    Real.rpow_mul (show 0 ≤ (u:ℝ) from u.property),← Real.mul_rpow hc (Real.rpow_nonneg (show 0 ≤ (x:ℝ) from x.property) _),
    ← Real.mul_rpow hc (Real.rpow_nonneg (show 0 ≤ (u:ℝ) from u.property) _)]
  exact gap_exponent_limit i (fun n => mul_nonneg hc ENNReal.toReal_nonneg)
    (fun n => mul_le_mul_of_nonneg_left (amp_mono _ hg.le _ (l n)) hc)
    ((cap_limit (α:=orderedAlpha i) hw hg y).const_mul c)
    ((cap_limit (α:=orderedAlpha i) hv hg y).const_mul c)

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.inc_mul
#print axioms SHEUnified.L14Increment.Band.gap_meas
#print axioms SHEUnified.L14Increment.clock_meas
#print axioms SHEUnified.L14Increment.clock_bound
#print axioms SHEUnified.L14Increment.clock_limit
