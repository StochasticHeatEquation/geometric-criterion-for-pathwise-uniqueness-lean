import Unified.Gain37.Balls
import MSGActual

/-! The original log-gain on admissible physical pairs. The sole upstream
estimate not invoked here is the old-center estimate. The terminal, visit and
sample-upper errors are paid on a single choice of the failed family. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor.Many (OldCenterInput many_input)
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ σ b : ℝ} {K : Law} {F : FM → ℝ} {A : Measure ℝ → ℝ}
set_option maxHeartbeats 1000000

theorem shared_log (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ) :
    ∃ L : ℝ, 1 ≤ L ∧ ShortBalls.{0} α γ L ∧
      (OldCenterInput.{0} d L → LogGain.{u} α γ d.C d.G) := by
  obtain ⟨L,hL,short,go⟩ := shared_grid_of_ancestors.{0} d
  refine ⟨L,hL,short,?_⟩
  intro old
  obtain ⟨W,_,_,_,_,_,e,c,hc,m,_⟩ := go old
  apply lift_log d.admissible
  by_contra fail
  obtain ⟨p,hp,hm,hu⟩ := ManyLog.select_sequence d e fail
  exact incompatible (x:=W.values d p) hc
    (m.mono fun N h => h p cap hp (entropy d p cap hp) (hm N))
    (sample_upper d W e (radius_of_return d.admissible r) p cap hp (Eventually.of_forall hu))

theorem many_samples_actual (d : Data α γ)
    (old : OldCenterInput.{0} d (lead d.admissible)) :
    ∃ W : Windows, ∃ e : Errors.{0} α γ W, ∃ c : ℝ, 0 < c ∧ Many d W e c :=
  many_samples d old (ManySamples.two_visits_actual_L53 d.admissible)

theorem log_gain_actual (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (old : OldCenterInput.{0} d (lead d.admissible)) :
    LogGain.{u} α γ d.C d.G :=
  log_gain_original d r (many_input old) (ManySamples.two_visits_actual_L53 d.admissible)

theorem paper_log_actual (d : Data α γ) (w : PaperWitness.{v} α γ K d.ρ F A)
    (old : OldCenterInput.{0} d (lead d.admissible)) :
    LogGain.{u} α γ d.C d.G :=
  log_gain_centers d w old (ManySamples.two_visits_actual_L53 d.admissible)

/-- Same ρ, σ and b, with the three strict room inequalities and C,G
chosen before requesting the old-center estimate for those data. -/
theorem actual_range (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G)
    (old : ∀ d : Data α γ, d.ρ = ρ → d.b = b → d.σ = σ → d.C = C → d.G = G →
      OldCenterInput.{0} d (lead ok)) : LogGain.{u} α γ C G :=
  log_gain_range ok r hk hs hs' hb room₁ room₂ room₃ C G hC hG
    (fun d h₁ h₂ h₃ h₄ h₅ => many_input (old d h₁ h₂ h₃ h₄ h₅))
    (ManySamples.two_visits_actual_L53 ok)

theorem strict_log (ok : RootAux.Admissible α γ) :
    ∃ (K : Law) (ρ : ℝ) (F : FM → ℝ) (A : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ F A ∧
      ∀ d : Data α γ, d.ρ = ρ → OldCenterInput.{0} d (lead ok) →
        LogGain.{u} α γ d.C d.G := by
  obtain ⟨J,s,H,B,w,_⟩ := strict.{v} ok
  refine ⟨J,s,H,B,w,?_⟩
  intro d eq old
  subst s
  exact paper_log_actual d w old

theorem actual_unit (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (old : ∀ d : Data α γ, d.ρ = ρ → OldCenterInput.{0} d (lead ok)) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ :=
  unit_original ok r large mid (fun d eq => many_input (old d eq))
    (ManySamples.two_visits_actual_L53 ok)

theorem paper_callback (ok : RootAux.Admissible α γ) (w : PaperWitness.{v} α γ K ρ F A)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (old : ∀ d : Data α γ, d.ρ = ρ → OldCenterInput.{0} d (lead ok)) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ :=
  actual_unit ok (paper_return w) large mid old

end Unified.Gain37
