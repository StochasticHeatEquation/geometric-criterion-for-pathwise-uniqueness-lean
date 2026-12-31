import L10Positive

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open Group02.RegDensity ClockRoot
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace
noncomputable section
namespace SHEUnified.TriHeat.JumpBand
set_option maxHeartbeats 1200000
set_option linter.unusedSectionVars false

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {M ε : ℝ}
    {S : ℝ≥0} {k : ℕ} {f g c : ScalarField Ω} {η K : ℝ} {ν : FiniteMeasure ℝ}
    {H : Input Ω} {J : ℝ≥0 → Ω → Conv.Space}

/-- A nonnegative representative of the finite-activity solution. The
coefficient clipping has disappeared from its actual equation. -/
theorem cut_solution (D : MarkedPRM δ P F) (he : 0 < ε) (hm : 0 < M) (hem : ε ≤ M)
    (hc : Multiplier F (active k) c K) (hn : ∀ t ω y, 0 ≤ c t ω y)
    (hη : 0 < η) (hl : lipRate (capOp D k hm S) (correction δ M) η * K < 1)
    (ν : FiniteMeasure ℝ) :
    ∃ g, Weighted P F S η g ∧ (∀ t ω y, 0 ≤ g t ω y) ∧
      EqualOn P S g (step (cutOp D k he hm S) ν (correction δ M) c g) := by
  obtain ⟨f,hf,hx⟩ := clipped_solution (d:=correction δ M)
    (cutSpec D k he hm S).adapt hη hc hl ν
  have hp := nonnegative_clipped D he hm hem hc hn hη hf hx
  refine ⟨up f,wt_up hf,fun _ _ _ => le_max_right _ _,EqualOn.trans (g:=f) ?_ hx⟩
  filter_upwards [hp] with ω hw
  filter_upwards [hw] with z hz
  exact max_eq_left hz

theorem down_dist (hf : PredictableField F f) (hg : PredictableField F g)
    (hng : ∀ t ω y, 0 ≤ g t ω y) :
    normη P S η (down f) ≤ normη P S η (f-g) := by
  suffices normη P S η (down f) ≤ ENNReal.ofReal 1 * normη P S η (f-g) by simpa
  refine norm_le_of_field (pred_down hf) (pred_sub hf hg) ?_
  intro t ω y
  rw [one_mul,Real.norm_eq_abs,Real.norm_eq_abs,down,abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_trans (by simpa only [Pi.sub_apply] using
    (show -f t ω y ≤ -(f t ω y - g t ω y) by linarith [hng t ω y])) (neg_le_abs _))
    (abs_nonneg _)

theorem bound_error (D : MarkedPRM δ P F) (he : 0 < ε) (hm : 0 < M) (hem : ε ≤ M)
    (hc : Multiplier F (active k) c K) (hη : 0 < η) {d : ℝ}
    (hf : Weighted P F S η f) (hg : Weighted P F S η g)
    (hx : EqualOn P S f (step (capOp D k hm S) ν d c f))
    (hy : EqualOn P S g (step (cutOp D k he hm S) ν d c g)) :
    normη P S η (f-g) ≤
      ENNReal.ofReal (lipRate (capOp D k hm S) d η * K) * normη P S η (f-g) +
      ENNReal.ofReal (lipRate (capOp D k he S) 0 η) * normη P S η (c*f) := by
  let B := cutOp D k he hm S
  let E := lin (capOp D k he S) 0 (c*f)
  have ha := (cutSpec D k he hm S).adapt
  have hz := hx.trans (step_split D he hm hem hc hf hη ν d)
  have hl : EqualOn P S (f-g) (step B ν d c f - step B ν d c g + E) := by
    filter_upwards [hz,hy] with ω hw hw'
    filter_upwards [hw,hw'] with z h1 h2
    change slice f ω z - slice g ω z = slice (step B ν d c f) ω z -
      slice (step B ν d c g) ω z + slice E ω z
    rw [h1,h2]
    change (slice (step B ν d c f) ω z + slice E ω z) - slice (step B ν d c g) ω z = _
    abel
  have hb := lin_bound (capSpec D k he S).adapt hη (prod_weight hc hf) 0
  refine (norm_congr hl).le.trans ?_
  exact (norm_add (pred_sub (step_weight ha hη hc hf).1 (step_weight ha hη hc hg).1)
    hb.1.1 S η).trans (add_le_add (step_bound (ν:=ν) (d:=d) ha hη hc hf hg) hb.2)

theorem down_real {x y v : ℝ≥0∞} {r b : ℝ}
    (hx : x ≠ ∞) (hv : v ≠ ∞) (hr : 0 ≤ r) (hb : 0 ≤ b) (hr1 : r < 1)
    (hy : y ≤ x) (h : x ≤ ENNReal.ofReal r * x + ENNReal.ofReal b * v) :
    (1-r)*y.toReal ≤ b*v.toReal := by
  have h1 := ENNReal.mul_ne_top (a:=ENNReal.ofReal r) ENNReal.ofReal_ne_top hx
  have h2 := ENNReal.mul_ne_top (a:=ENNReal.ofReal b) ENNReal.ofReal_ne_top hv
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨h1,h2⟩) h
  rw [ENNReal.toReal_add h1 h2,ENNReal.toReal_mul,ENNReal.toReal_mul,
    ENNReal.toReal_ofReal hr,ENNReal.toReal_ofReal hb] at he
  exact (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hx hy) (sub_nonneg.mpr hr1.le)).trans
    (by linarith)

end SHEUnified.TriHeat.JumpBand
end
