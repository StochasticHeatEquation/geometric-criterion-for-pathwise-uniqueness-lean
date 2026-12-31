import GrowthReturn15
import Unified.DotTakeover.Group07.Room

noncomputable section
open MeasureTheory Filter Topology ProbabilityTheory SheTheorem Unified
open Unified.Couple Local16 Stable
open Unified.Local17.Physical (powerIndex)
open Unified.ManyLog (LogGain)
open scoped NNReal ENNReal
namespace SHEUnified.DC30.Growth15
universe v
variable {α γ ρ c C H ε : ℝ}

open Unified.Local17.Physical (Law actualLaw radiusLimit transition)
open Unified.ManyLog (Return exponentA)
universe w

/-- A version quantified over the original c,C,H,ε rather than a single event.
    No geometric, restart or return estimate occurs in the last hypothesis. -/
theorem ordered_growth (ok : RootAux.Admissible α γ) (hk : powerIndex α γ + ρ < 1)
    (logGain : ∀ Cstar G : ℝ, 0 < Cstar → 0 < G → LogGain.{v} α γ Cstar G) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, powerIndex α γ + 1/2 < H → 0 < ε →
      OriginalWithEvent.{v} α γ c C H ε :=
  fun _ _ hc hlt _ _ hH he =>
    exact_event_of_log ok.lower ok.upper ok.power ok.sub hk hc hlt hH he logGain

theorem ordered_growth_unit (ok : RootAux.Admissible α γ) (hk : powerIndex α γ + ρ < 1)
    (unit : UnitGain.{v} α γ) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, powerIndex α γ + 1/2 < H → 0 < ε →
      OriginalWithEvent.{v} α γ c C H ε :=
  fun _ _ hc hlt _ _ hH he =>
    exact_event_of_unit ok.lower ok.upper ok.power ok.sub hk hc hlt hH he unit

/-- In particular the original return exponent can be used verbatim, for
    an arbitrary return-law universe and an arbitrary physical universe. -/
theorem original_return (ok : RootAux.Admissible α γ)
    (ret : Return.{w} α γ ρ) (hk : powerIndex α γ + ρ < 1)
    (gain : Return.{w} α γ ρ → powerIndex α γ + ρ < 1 → UnitGain.{v} α γ) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, exponentA α γ < H → 0 < ε →
      OriginalWithEvent.{v} α γ c C H ε :=
  ordered_growth_unit ok hk (gain ret hk)

/-- Exact numerical premises of the log-gain lemma at the single prescribed
    return exponent. The underlying exponent and the strict regime are fixed. -/
def NumericLog (α γ ρ : ℝ) : Prop :=
  ∀ b σ : ℝ, 0 < b → 0 < σ → σ < ρ → 2*σ + powerIndex α γ/2 < 1 →
    0 < b/exponentA α γ - exponentA α γ - 1 + σ →
    0 < 1/2 - b*(1-1/exponentA α γ) →
    ∀ Cstar G : ℝ, 0 < Cstar → 0 < G → LogGain.{v} α γ Cstar G

/-- These two implications are the closed-endpoint conclusions of
    quantitative_return_at_witness, evaluated at j = α γ. -/
def Quantitative (k ρ : ℝ) : Prop :=
  (3/4 ≤ k → k < 1 → 1-k < ρ) ∧
  (Real.sqrt (3/2)-1/2 ≤ k → k ≤ 3/4 → 9*k-13/2 < ρ)

theorem domain_of_return (ok : RootAux.Admissible α γ) (hr : 0 < ρ)
    (hk : powerIndex α γ + ρ < 1) :
    1 ≤ α * γ ∧ α * γ < 3*(α-1)/2 ∧ (α*γ)/α = γ ∧
      (3-α)/(2*(α-α*γ)) = powerIndex α γ := by
  have ha := zero_lt_one.trans ok.lower
  have hd := sub_pos.mpr (mul_lt_of_lt_one_right ha ok.sub)
  have e : powerIndex α γ < 1 := by linarith
  unfold powerIndex at e
  have l := (div_lt_iff₀ (by positivity : 0 < 2*(α-α*γ))).mp e
  exact ⟨by simpa only [mul_comm γ α] using ok.low,by linarith,mul_div_cancel_left₀ γ ha.ne',rfl⟩

theorem half_index (ok : RootAux.Admissible α γ) : 1/2 ≤ powerIndex α γ := by
  have ha := zero_lt_one.trans ok.lower
  have hd := sub_pos.mpr (mul_lt_of_lt_one_right ha ok.sub)
  exact (le_div_iff₀ (by positivity : 0 < 2*(α-α*γ))).mpr (by linarith [ok.upper,ok.low])

theorem numeric_to_log (ok : RootAux.Admissible α γ)
    (hr : 0 < ρ) (hk : powerIndex α γ + ρ < 1)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1 - powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9 * powerIndex α γ - 13/2 ≤ ρ)
    (gain : NumericLog.{v} α γ ρ) :
    ∀ Cstar G : ℝ, 0 < Cstar → 0 < G → LogGain.{v} α γ Cstar G := by
  have half := half_index ok
  obtain ⟨_,σ,b,hs,hs',hb,h₁,h₂,h₃⟩ :=
    Unified.Group07.exponent_room (a:=exponentA α γ) half rfl hr (by linarith) hk large mid
  exact gain b σ hb hs hs' h₃ h₁ h₂

/-- The whole low-k range, including its upper endpoint and a=1,
    needs no quantitative-return assumption. -/
theorem numeric_low (ok : RootAux.Admissible α γ)
    (hr : 0 < ρ) (hk : powerIndex α γ + ρ < 1)
    (low : powerIndex α γ ≤ Real.sqrt (3/2) - 1/2)
    (gain : NumericLog.{v} α γ ρ) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, exponentA α γ < H → 0 < ε →
      OriginalWithEvent.{v} α γ c C H ε := by
  have h : Real.sqrt (3/2) - 1/2 < 3/4 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3/2)]
  exact ordered_growth ok hk (numeric_to_log ok hr hk
    (fun ge _ => ((low.trans_lt h).not_ge ge).elim)
    (fun gt _ => (low.not_gt gt).elim) gain)

/-- Full numerical version. The strict two-branch input is displayed explicitly. -/
theorem numeric_all (ok : RootAux.Admissible α γ)
    (hr : 0 < ρ) (hk : powerIndex α γ + ρ < 1)
    (q : Quantitative (powerIndex α γ) ρ) (gain : NumericLog.{v} α γ ρ) :
    ∀ c C : ℝ, 0 < c → c < C → ∀ H ε : ℝ, exponentA α γ < H → 0 < ε →
      OriginalWithEvent.{v} α γ c C H ε :=
  ordered_growth ok hk (numeric_to_log ok hr hk
    (fun ge lt => (q.1 ge lt).le) (fun gt lt => (q.2 gt.le lt.le).le) gain)

/-- The same V11 kernel, exponent, b and radius pass to a gain theorem.
    Only the exponent named by the original return bound is used. -/
theorem growth_at_radius {K : Law} {τ b r : ℝ}
    (ok : RootAux.Admissible α γ) (ret : Return.{w} α γ ρ)
    (hk : powerIndex α γ + ρ < 1) (actual : actualLaw.{w} K α γ)
    (spec : spectralRead K (powerIndex α γ) τ)
    (hb : b ∈ Set.Ioo (0:ℝ) 1) (rad : radiusLimit (transition K (powerIndex α γ) b) r)
    (val : b^τ = r)
    (gain : actualLaw.{w} K α γ → b ∈ Set.Ioo (0:ℝ) 1 →
      radiusLimit (transition K (powerIndex α γ) b) r → b^ρ = r →
      powerIndex α γ + ρ < 1 → UnitGain.{v} α γ) :
    ρ = τ ∧ b^ρ = r ∧ ∀ c C : ℝ, 0 < c → c < C →
      ∀ H ε : ℝ, exponentA α γ < H → 0 < ε → OriginalWithEvent.{v} α γ c C H ε := by
  have eq := exponent_unique ret ((return_iff_same_law actual).mpr (bounds_of_spectral spec))
  have e : b^ρ = r := by rw [eq,val]
  exact ⟨eq,e,ordered_growth_unit ok hk (gain actual hb rad e hk)⟩

end SHEUnified.DC30.Growth15
end
