import Unified.Gain37.Master

/-! Original log-gain range and the exact ordered-growth callback. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor (domain)
open G23.Sampling (Profile)
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ σ b : ℝ} {K : Law} {F : FM → ℝ} {A : Measure ℝ → ℝ}
set_option maxHeartbeats 1200000

theorem witness_log_gain (ok : RootAux.Admissible α γ)
    (wp : PaperWitness.{v} α γ K ρ F A) (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G) : LogGain.{u} α γ C G := by
  let d : Data α γ :=
    ⟨ρ,σ,b,C,G,ok,wp.2.2.2.1.1.1,wp.2.2.2.1.1.2,hk,hs,hs',room₃,hb,room₁,room₂,hC,hG⟩
  exact full_log d wp

theorem physical_log_gain_original (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G) : LogGain.{u} α γ C G := by
  obtain ⟨K',ρ',F',A',wp,_⟩ := strict.{v} ok
  have hρ := same_return wp r
  rw [← hρ] at wp
  exact witness_log_gain ok wp hk hs hs' hb room₁ room₂ room₃ C G hC hG

/-- Keep the L17 or L22 witness and all mass cutoffs in place.
Only the exponent-room implications enter here. -/
theorem full_unit (ok : RootAux.Admissible α γ) (wp : PaperWitness.{v} α γ K ρ F A)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  intro hk
  have half : 1/2 ≤ powerIndex α γ := by
    have ha := zero_lt_one.trans ok.lower
    have hn := ok.upper
    have hj := ok.low
    have hd := sub_pos.mpr (mul_lt_of_lt_one_right ha ok.sub)
    exact (le_div_iff₀ (by positivity : 0 < 2*(α-α*γ))).mpr (by nlinarith)
  have hh := wp.2.2.2.1.1
  obtain ⟨_,σ,b',hσ,hσ',hb,h₁,h₂,h₃⟩ :=
    Unified.Group07.exponent_room (a:=exponentA α γ) half rfl hh.1 hh.2 hk large mid
  apply endpoint_of_log
  intro C G hC hG
  let d : Data α γ := ⟨ρ,σ,b',C,G,ok,hh.1,hh.2,hk,hσ,hσ',h₃,hb,h₁,h₂,hC,hG⟩
  exact full_log d wp

theorem full_callback (ok : RootAux.Admissible α γ)
    (wp : PaperWitness.{v} α γ K ρ F A)
    (quant : Quantitative α γ ρ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  intro hk
  obtain ⟨jl,ju⟩ := quant_range ok wp.2.2.2.1.1.1 hk
  obtain ⟨big,mid⟩ := quant ok.lower ok.upper jl ju
  refine full_unit ok wp (fun l h => (big l h).le)
    (fun l h => (mid l.le h.le).le) hk

/-- The low branch includes equality and needs no quantitative record. -/
theorem full_small (ok : RootAux.Admissible α γ) (wp : PaperWitness.{v} α γ K ρ F A)
    (small : powerIndex α γ ≤ Real.sqrt (3/2) - 1/2) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  refine full_unit ok wp ?_ (fun h => (not_lt.mpr small h).elim)
  intro h _
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)]

/-- Exact argument shape of the Growth17 family. No fixed scale or
bound is introduced when the two positive constants are quantified. -/
theorem family_endpoint (wp : PaperWitness.{v} α γ K ρ F A)
    (fam : ∃ σ β : ℝ, ∀ C g : ℝ, 0 < C → 0 < g →
      ∃ d : Data α γ, d.ρ = ρ ∧ d.σ = σ ∧ d.b = β ∧ d.C = C ∧ d.G = g) :
    Endpoint.{u} α γ := by
  obtain ⟨_,_,mk⟩ := fam
  apply endpoint_of_log
  intro C g hC hg
  obtain ⟨d,eq,_,_,rfl,rfl⟩ := mk C g hC hg
  rw [← eq] at wp
  exact full_log d wp

theorem physical_unit_gain (ok : RootAux.Admissible α γ) (wp : PaperWitness.{v} α γ K ρ F A)
    (hk : powerIndex α γ + ρ < 1) (quant : Quantitative α γ ρ) :
    Endpoint.{0} α γ :=
  full_callback ok wp quant hk

end Unified.Gain37
