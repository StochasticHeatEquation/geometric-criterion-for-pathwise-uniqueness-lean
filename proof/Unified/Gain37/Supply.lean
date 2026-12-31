import Unified.Gain37.Original

/-! Dispatch to the exact L22 input. The only use of the quantitative
return inequalities is in choosing the two exponents in the ordered-growth
proof. They are vacuous on the closed interval k ≤ √(3/2) - 1/2. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog Local16 Local17.Physical
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ σ b : ℝ} {K : Law} {F : FM → ℝ} {A : Measure ℝ → ℝ}
set_option maxHeartbeats 1000000

theorem explicit_unit (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (old : OldCenterLemma.{v} α γ ρ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ :=
  fun hk => endpoint_of_log (fun C G hC hG =>
    original_log ok r hk hs hs' hb room₁ room₂ room₃ C G hC hG old)

theorem selected_unit (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (old : ∀ d : Data α γ, d.ρ = ρ → SelectedCenters d) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  intro hk
  obtain ⟨J,s,H,B,w,hh,_⟩ := strict.{v} ok
  obtain rfl := same_return w r
  have half : 1/2 ≤ powerIndex α γ := by
    have ha := zero_lt_one.trans ok.lower
    have hn := ok.upper
    have hj := ok.low
    have hd := sub_pos.mpr (mul_lt_of_lt_one_right ha ok.sub)
    exact (le_div_iff₀ (by positivity : 0 < 2*(α-α*γ))).mpr (by nlinarith)
  obtain ⟨_,σ,b',hσ,hσ',hb,h₁,h₂,h₃⟩ :=
    Unified.Group07.exponent_room (a:=exponentA α γ) half rfl hh.1 hh.2 hk large mid
  apply endpoint_of_log
  intro C G hC hG
  exact selected_log ⟨ρ,σ,b',C,G,ok,hh.1,hh.2,hk,hσ,hσ',h₃,hb,h₁,h₂,hC,hG⟩ r (old _ rfl)

theorem original_unit (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (old : OldCenterLemma.{v} α γ ρ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  apply selected_unit ok r large mid
  intro d eq
  exact selected_of_pointwise d (trials_pointwise d (eq.symm ▸ r) (old_trials d eq old))

/-- The small-k route includes k=k₀ and uses no certificate or quantitative gap. -/
theorem small_unit (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (small : powerIndex α γ ≤ Real.sqrt (3/2) - 1/2)
    (old : OldCenterLemma.{v} α γ ρ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  refine original_unit ok r ?_ (fun h => (not_lt.mpr small h).elim) old
  intro h _
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)]

/-- The exact parameter range for the original quantitative-return lemma
is proved here from the strict premise, including the lower endpoint j=1. -/
theorem quant_range (ok : RootAux.Admissible α γ)
    (hp : 0 < ρ) (hk : powerIndex α γ + ρ < 1) :
    1 ≤ α*γ ∧ α*γ < 3*(α-1)/2 := by
  have ha := zero_lt_one.trans ok.lower
  have hd := sub_pos.mpr (mul_lt_of_lt_one_right ha ok.sub)
  have kh : powerIndex α γ < 1 := by linarith
  have kl := (div_lt_iff₀ (by positivity : 0 < 2*(α-α*γ))).mp kh
  exact ⟨by simpa only [mul_comm] using (div_le_iff₀ ha).mp ok.power,by linarith⟩

/-- The reported quantitative-return statement has overlapping endpoints.
Only this callback needs its inequalities outside the small interval. -/
def Quantitative (α γ ρ : ℝ) : Prop :=
  1 < α → α ≤ 2 → 1 ≤ α*γ → α*γ < 3*(α-1)/2 →
    (3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ < ρ) ∧
    (Real.sqrt (3/2) - 1/2 ≤ powerIndex α γ → powerIndex α γ ≤ 3/4 →
      9*powerIndex α γ - 13/2 < ρ)

theorem original_callback (ok : RootAux.Admissible α γ) (w : PaperWitness.{v} α γ K ρ F A)
    (quant : Quantitative α γ ρ) (old : OldCenterLemma.{0} α γ ρ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  intro hk
  obtain ⟨jl,ju⟩ := quant_range ok w.2.2.2.1.1.1 hk
  obtain ⟨big,mid⟩ := quant ok.lower ok.upper jl ju
  exact original_unit ok (paper_return w) (fun l h => (big l h).le)
    (fun l h => (mid l.le h.le).le) old hk

/-- The spectral law and return exponent are obtained from admissibility.
The same witness is used by both consumers. -/
theorem strict_callback (ok : RootAux.Admissible α γ) :
    ∃ (K : Law) (ρ : ℝ) (F : FM → ℝ) (A : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ F A ∧
      (OldCenterLemma.{0} α γ ρ → Quantitative α γ ρ →
        powerIndex α γ + ρ < 1 → Endpoint.{u} α γ) := by
  obtain ⟨J,s,H,B,w,_⟩ := strict.{v} ok
  exact ⟨J,s,H,B,w,fun old quant => original_callback ok w quant old⟩

end Unified.Gain37
