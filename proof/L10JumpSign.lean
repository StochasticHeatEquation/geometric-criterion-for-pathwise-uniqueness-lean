import L10Bound
import L10Limit
import TriHeatFiniteJump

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

theorem down_zero (D : MarkedPRM δ P F) (hm : 0 < M)
    (hc : Multiplier F (active k) c K) (hn : ∀ t ω y, 0 ≤ c t ω y)
    (hη : 0 < η) (hl : lipRate (capOp D k hm S) (correction δ M) η * K < 1)
    (hf : Weighted P F S η f)
    (hx : EqualOn P S f (step (capOp D k hm S) ν (correction δ M) c f)) :
    normη P S η (down f) = 0 := by
  let r := lipRate (capOp D k hm S) (correction δ M) η * K
  let y := normη P S η (down f)
  let v := normη P S η (c*f)
  have hr : 0 ≤ r := mul_nonneg (lipRate_nn _ _ hη) hc.nonneg
  have hb : ∀ᶠ ε in 𝓝[>] (0:ℝ), (1-r)*y.toReal ≤ smallRate δ η ε * v.toReal := by
    filter_upwards [self_mem_nhdsWithin,
      eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hm)] with ε hε hε'
    have he : 0 < ε := hε
    obtain ⟨g,hg,hng,hy⟩ := cut_solution D he hm hε'.le hc hn hη hl ν
    rw [← rate_eq D k he S η]
    exact down_real (hf.sub hg).2 (prod_weight hc hf).2 hr (lipRate_nn _ _ hη)
      hl (down_dist hf.1 hg.1 hng) (bound_error D he hm hε'.le hc hη hf hg hx hy)
  have ht : Tendsto (fun ε => smallRate δ η ε * v.toReal) (𝓝[>] 0) (𝓝 0) := by
    simpa using (rate_small δ η).mul_const v.toReal
  have h0 := le_of_tendsto_of_tendsto tendsto_const_nhds ht hb
  have hy : y ≠ ∞ := by
    have hp : PredictableField F (0 : ScalarField Ω) := measurable_const
    have h := down_dist (P:=P) (S:=S) (η:=η) hf.1 hp (fun _ _ _ => le_rfl)
    rw [sub_zero] at h
    exact ne_top_of_le_ne_top hf.2 h
  by_contra hh
  exact (not_lt.mpr h0) (mul_pos (sub_pos.mpr hl) (ENNReal.toReal_pos hh hy))

/-- The exact cap operator, every positive real cap and every finite strip.
The large-mark compensator and the given driver are retained. -/
theorem cap_sign (D : MarkedPRM δ P F) (k : ℕ) (hm : 0 < M) (S : ℝ≥0) :
    WeightedSign (capOp D k hm S) (correction δ M) k := by
  intro ν c f K η₀ hη₀ hf₀ hc hn he
  obtain ⟨η,hη,hb,hl⟩ := choose_large (capOp D k hm S) (correction δ M) K η₀
  have hf := wt_larger hf₀ hb
  have hx : EqualOn P S f (step (capOp D k hm S) ν (correction δ M) c f) := by
    filter_upwards [he,step_read (ν:=ν) (d:=correction δ M)
      (capSpec D k hm S).adapt hη hc hf] with ω h1 h2
    exact h1.trans h2.symm
  have hd := down_zero D hm hc hn hη hl hf hx
  have hp : PredictableField F (0 : ScalarField Ω) := measurable_const
  have hz := equal_of_zero (P:=P) (η:=η) (S:=S) (pred_down hf.1) hp (by rwa [sub_zero])
  filter_upwards [hz] with ω hw
  filter_upwards [hw] with z hz'
  exact neg_nonpos.mp ((le_max_left (-slice f ω z) 0).trans_eq hz')

end SHEUnified.TriHeat.JumpBand

namespace SHEUnified.TriHeat
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P] {δ : Stable.Index}

/-- Unconditional input B for TriHeatFinite. -/
theorem jump_sign (D : MarkedPRM δ P F) : JumpSign D :=
  fun k i T _ _ => JumpBand.cap_sign D k (by positivity : 0 < (i:ℝ)+1) T

theorem finite_jump_unconditional (D : MarkedPRM δ P F) {γ : ℝ}
    (p : RootAux.Admissible δ.val γ) (ν : FiniteMeasure ℝ) {u : Paths.Field Ω}
    (hu : Paths.PredictableField F.predictable u) :
    ∃ V, Approx (.marked D) p ν u V :=
  finite_jump D p ν hu (jump_sign D)

end SHEUnified.TriHeat
end
