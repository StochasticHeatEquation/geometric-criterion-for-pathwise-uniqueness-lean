import Unified.Gain37.Lift
import Unified.Gain37.Endpoint
import Unified.DotTakeover.Group07.Room

/-! The bounds K,z and then η,R are chosen only once for all ambient
universes by lifting the same inequality from real pairs on a small space. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ σ b C G L : ℝ} {K : Law} {F : FM → ℝ} {A : Measure ℝ → ℝ}

theorem log_gain (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (hL : 0 < L) (short : ShortBalls.{0} α γ L)
    (anc : LocalizedAncestorSum.{0} d L) (two : TwoVisits.{0} α γ) :
    LogGain.{u} α γ d.C d.G :=
  lift_log d.admissible (log_small d r hL short anc two)

theorem paper_log (d : Data α γ) (w : PaperWitness.{v} α γ K d.ρ F A)
    (hL : 0 < L) (short : ShortBalls.{0} α γ L)
    (anc : LocalizedAncestorSum.{0} d L) (two : TwoVisits.{0} α γ) :
    LogGain.{u} α γ d.C d.G := by
  obtain ⟨W,e,c,hc,m⟩ := many_original d hL short anc two
  exact lift_log d.admissible (ManyLog.log_gain d W e hc m
    (sample_upper d W e (radius_of_paper d.admissible w)) (entropy d))

/-- Original parameter order. Ancestors are requested only at these
specific data and the same constant as the translated short tests. -/
theorem full_range (ok : RootAux.Admissible α γ)
    (w : PaperWitness.{v} α γ K ρ F A) (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G)
    (hL : 0 < L) (short : ShortBalls.{0} α γ L)
    (anc : LocalizedAncestorSum.{0} (α:=α) (γ:=γ)
      ⟨ρ,σ,b,C,G,ok,w.2.2.2.1.1.1,w.2.2.2.1.1.2,hk,hs,hs',room₃,hb,room₁,room₂,hC,hG⟩ L)
    (two : TwoVisits.{0} α γ) : LogGain.{u} α γ C G :=
  paper_log ⟨ρ,σ,b,C,G,ok,w.2.2.2.1.1.1,w.2.2.2.1.1.2,hk,hs,hs',room₃,hb,room₁,room₂,hC,hG⟩
    w hL short anc two

theorem original_range (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G)
    (hL : 0 < L) (short : ShortBalls.{0} α γ L)
    (anc : ∀ d : Data α γ, d.ρ = ρ → d.b = b → d.σ = σ → d.C = C → d.G = G →
      LocalizedAncestorSum.{0} d L)
    (two : TwoVisits.{0} α γ) : LogGain.{u} α γ C G := by
  obtain ⟨J,r',H,B,w,_⟩ := strict.{v} ok
  obtain rfl := same_return w r
  exact full_range ok w hk hs hs' hb room₁ room₂ room₃ C G hC hG hL short
    (anc _ rfl rfl rfl rfl rfl) two

/-- The room lemma is needed only by the ordered-growth consumer.
No quantitative-return inequality is required by original_range. -/
theorem ordered (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (hL : 0 < L) (short : ShortBalls.{0} α γ L)
    (anc : ∀ d : Data α γ, d.ρ = ρ → LocalizedAncestorSum.{0} d L)
    (two : TwoVisits.{0} α γ) (hk : powerIndex α γ + ρ < 1) :
    ∀ C G : ℝ, 0 < C → 0 < G → LogGain.{u} α γ C G := by
  obtain ⟨J,r',H,B,w,hh,_⟩ := strict.{v} ok
  obtain rfl := same_return w r
  have half : 1/2 ≤ powerIndex α γ := by
    have ha := zero_lt_one.trans ok.lower
    have hn := ok.upper
    have hj := ok.low
    have hd := sub_pos.mpr (mul_lt_of_lt_one_right ha ok.sub)
    exact (le_div_iff₀ (by positivity : 0 < 2*(α-α*γ))).mpr (by nlinarith)
  obtain ⟨_,σ,b',hσ,hσ',hb,h₁,h₂,h₃⟩ :=
    Unified.Group07.exponent_room (a:=exponentA α γ) half rfl hh.1 hh.2 hk large mid
  intro C G hC hG
  exact full_range ok w hk hσ hσ' hb h₁ h₂ h₃ C G hC hG hL short (anc _ rfl) two

theorem unit_gain (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (hL : 0 < L) (short : ShortBalls.{0} α γ L)
    (anc : ∀ d : Data α γ, d.ρ = ρ → LocalizedAncestorSum.{0} d L)
    (two : TwoVisits.{0} α γ) : powerIndex α γ + ρ < 1 → Endpoint.{u} α γ :=
  fun hk => endpoint_of_log (ordered ok r large mid hL short anc two hk)

end Unified.Gain37
