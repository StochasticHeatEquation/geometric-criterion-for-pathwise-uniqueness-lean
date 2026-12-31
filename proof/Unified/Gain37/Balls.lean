import Unified.Gain37.Full
import Unified.Laplace30.ShortLaplaceProof
import Unified.DotTakeover.LocalizedAncestor.ManyAdapter

/-! Specialization only of L30's short estimate. The same constant is
chosen before v, radius, height and center. The ordinary pair carries
both original solutions and their shared driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical Laplace30
open DotTakeover.LocalizedAncestor.Many (OldCenterInput many_input)
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ σ b : ℝ} {K : Law} {F : FM → ℝ} {A : Measure ℝ → ℝ}
set_option maxHeartbeats 1000000

def family (r z : ℝ) : Set (ℝ → ℝ) :=
  {f | ∃ y : ℝ, |y| ≤ 2 ∧ f = price y r z}

theorem family_test {r z : ℝ} (hz : 0 < z) :
    ∀ f ∈ family r z, Test f z⁻¹ := by
  rintro f ⟨y,_,rfl⟩
  refine ⟨measurable_const.indicator measurableSet_ball,?_,?_⟩
  · intro x
    by_cases hx : x ∈ Metric.ball y r <;> simp [price,hx,hz.le]
  · intro x
    by_cases hx : x ∈ Metric.ball y r <;> simp [price,hx,hz.le]

theorem family_decay (r z : ℝ) : UniformDecay (family r z) := by
  intro ε hε
  refine ⟨r+2,?_⟩
  rintro _ ⟨y,hy,rfl⟩ x hx
  have no : x ∉ Metric.ball y r := by
    intro he
    rw [Metric.mem_ball,Real.dist_eq] at he
    have t := abs_add_le (x-y) y
    rw [sub_add_cancel] at t
    linarith
  simpa only [price,indicator_of_notMem no] using hε.le

theorem balls (ok : RootAux.Admissible α γ) :
    ∃ L : ℝ, 1 ≤ L ∧ ShortBalls.{u} α γ L := by
  obtain ⟨L,hL,t⟩ := ShortTransfer.short_laplace_cut.{u}
    ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩
  refine ⟨L,hL,?_⟩
  intro v r z hv _ hz ε hε
  obtain ⟨ξ,R,hξ,hR,go⟩ := t v.toNNReal (Real.toNNReal_pos.mpr hv)
    (family r z) z⁻¹ (family_test hz) (family_decay r z) ε hε
  refine ⟨ξ,R,hξ,hR,?_⟩
  intro o ho y hy
  have h := (go (ofFixed o.coef) ho.2.1 ho.2.2 o.Ω o.P o.F o.input
    (price y r z) ⟨y,hy,rfl⟩ o.base o.inc o.X o.Y o.x o.y o.upper o.lower).2
  have mass_eq : mass o.inc = (o.inc.mass:ℝ) := by
    rw [mass,measureReal_def,← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  simp only [payoff, price_obs, mass_eq, Real.coe_toNNReal _ hv.le] at h
  exact h

/-- The chosen leading constant is external to all grid parameters and
all starts. It is internal to this argument and never part of UnitGain. -/
def lead (ok : RootAux.Admissible α γ) := Classical.choose (balls.{0} ok)

theorem lead_pos (ok : RootAux.Admissible α γ) : 0 < lead ok :=
  zero_lt_one.trans_le (Classical.choose_spec (balls.{0} ok)).1

theorem lead_short (ok : RootAux.Admissible α γ) : ShortBalls.{0} α γ (lead ok) :=
  (Classical.choose_spec (balls.{0} ok)).2

theorem log_gain_original (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (anc : LocalizedAncestorSum.{0} d (lead d.admissible)) (two : TwoVisits.{0} α γ) :
    LogGain.{u} α γ d.C d.G :=
  log_gain d r (lead_pos d.admissible) (lead_short d.admissible) anc two

theorem log_gain_centers (d : Data α γ) (w : PaperWitness.{v} α γ K d.ρ F A)
    (old : OldCenterInput.{0} d (lead d.admissible)) (two : TwoVisits.{0} α γ) :
    LogGain.{u} α γ d.C d.G :=
  paper_log d w (lead_pos d.admissible) (lead_short d.admissible) (many_input old) two

theorem many_samples (d : Data α γ)
    (old : OldCenterInput.{0} d (lead d.admissible)) (two : TwoVisits.{0} α γ) :
    ∃ W : Windows, ∃ e : Errors.{0} α γ W, ∃ c : ℝ, 0 < c ∧ Many d W e c :=
  many_original d (lead_pos d.admissible) (lead_short d.admissible) (many_input old) two

theorem log_gain_range (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G)
    (anc : ∀ d : Data α γ, d.ρ = ρ → d.b = b → d.σ = σ → d.C = C → d.G = G →
      LocalizedAncestorSum.{0} d (lead ok))
    (two : TwoVisits.{0} α γ) : LogGain.{u} α γ C G :=
  original_range ok r hk hs hs' hb room₁ room₂ room₃ C G hC hG
    (lead_pos ok) (lead_short ok) anc two

theorem unit_original (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (anc : ∀ d : Data α γ, d.ρ = ρ → LocalizedAncestorSum.{0} d (lead ok))
    (two : TwoVisits.{0} α γ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ :=
  unit_gain ok r large mid (lead_pos ok) (lead_short ok) anc two

theorem paper_unit (ok : RootAux.Admissible α γ) (w : PaperWitness.{v} α γ K ρ F A)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (old : ∀ d : Data α γ, d.ρ = ρ → OldCenterInput.{0} d (lead ok))
    (two : TwoVisits.{0} α γ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ :=
  unit_original ok (paper_return w) large mid (fun d eq => many_input (old d eq)) two

end Unified.Gain37
