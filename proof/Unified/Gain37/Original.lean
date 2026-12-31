import Unified.Gain37.Trial

/-! Old-center estimates are needed only at the original selected sequence.
The right-hand side of failure_on_trials contains every quantitative
sampling parameter and the actual realized ordinary kernels. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.Gain37
open ManyLog ManySamples Local16 Local17.Physical
open DotTakeover.LocalizedAncestor (Trial Laws GridLoss TerminalLoss PointwiseAncestors
  atCenter domain Lower lower_of_error)
open DotTakeover.LocalizedAncestor.Many (oldAt old_eq liftPair)
open SHEUnified.Group12 (PaperWitness)
universe u v
variable {α γ ρ σ b : ℝ} {p : ℕ → ManyLog.Pair.{0} α γ}
set_option maxHeartbeats 1500000

def CenterOn (S : ℕ → Trial.{0} α γ) (t y : ℝ) :=
  ∃ L C₃ c : ℝ, 0 < L ∧ 0 < C₃ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
    Lower (c*N) (fun n => atCenter (S n) L C₃ N t y)

theorem center_eq (p : ℕ → Pair.{0} α γ) (t y : ℝ) :
    CenterOn (fun n => liftPair (p n)) t y ↔ AtCenter p t y := by
  constructor
  · rintro ⟨L,B,c,hL,hB,hc,go⟩
    refine ⟨L,B,c,hL,hB,hc,?_⟩
    filter_upwards [go] with N hN
    obtain ⟨e,_,lim,low⟩ := hN
    exact ⟨e,lim,by simpa only [old_eq] using low⟩
  · rintro ⟨L,B,c,hL,hB,hc,go⟩
    refine ⟨L,B,c,hL,hB,hc,?_⟩
    filter_upwards [go] with N hN
    obtain ⟨e,lim,low⟩ := hN
    exact lower_of_error lim (by simpa only [old_eq] using low)

/-- Consequence of the negation alone. In particular, the old-center
assertion fails for almost every center in the original rectangle. -/
theorem failure_on_trials (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (fail : ¬ LogGain.{u} α γ d.C d.G) :
    ∃ S : ℕ → Trial.{0} α γ, ∃ s : DotTakeover.LocalizedAncestor.Sampling.{v,0} S,
      s.ρ = d.ρ ∧ s.σ = d.σ ∧ s.b = d.b ∧ s.Cstar = d.C ∧ s.G = d.G ∧ s.K = cap ∧
      ∃ K : Laws, DotTakeover.LocalizedAncestor.Ordinary S K ∧
        TerminalLoss S K (lead d.admissible) ∧ GridLoss S K (lead d.admissible) ∧
          ∀ᵐ z ∂domain 1, ¬ CenterOn S z.1 z.2 := by
  obtain ⟨p,hp,_,term,_,zero⟩ := selected_failure d r (fun _ => []) fail
  refine ⟨fun n => liftPair (p n),sample_data d r hp,rfl,rfl,rfl,rfl,rfl,rfl,
    ordinary_laws d p,realized d,terminal_rates d _ (realized d) term,grid_rates d term,?_⟩
  exact zero.mono fun z hz h => hz ((center_eq p z.1 z.2).mp h)

/-- This is one input from L01 in L50's notation. All constants and
the first large N may depend on S,t,y. The law and grid hypotheses here
are *provided* to the producer of the old-center estimate. -/
def OldOnTrials (d : Data α γ) : Prop :=
  ∀ S : ℕ → Trial.{0} α γ, ∀ s : DotTakeover.LocalizedAncestor.Sampling.{v,0} S,
    s.ρ = d.ρ → s.σ = d.σ → s.b = d.b → s.Cstar = d.C → s.G = d.G → s.K = cap →
    ∀ K : Laws, DotTakeover.LocalizedAncestor.Ordinary S K →
      TerminalLoss S K (lead d.admissible) → GridLoss S K (lead d.admissible) →
        PointwiseAncestors S

theorem trials_pointwise (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (old : OldOnTrials.{v} d) : Pointwise d := by
  intro p hp _ term
  apply pointwise_bridge
  exact old _ (sample_data d r hp) rfl rfl rfl rfl rfl rfl
    (ordinary_laws d p) (realized d) (terminal_rates d _ (realized d) term) (grid_rates d term)

theorem trials_log (d : Data α γ) (r : ManyLog.Return.{v} α γ d.ρ)
    (old : OldOnTrials.{v} d) : LogGain.{u} α γ d.C d.G :=
  pointwise_log d r (trials_pointwise d r old)

/-- Every numerical argument in the original theorem is explicit.
There are no quantitative-return side conditions in this statement. -/
theorem trials_range (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G)
    (old : ∀ d : Data α γ, d.ρ = ρ → d.b = b → d.σ = σ → d.C = C → d.G = G →
      OldOnTrials.{v} d) : LogGain.{u} α γ C G := by
  obtain ⟨J,s,F,A,w,rs,_⟩ := strict.{v} ok
  obtain rfl := same_return w r
  exact trials_log ⟨ρ,σ,b,C,G,ok,rs.1,rs.2,hk,hs,hs',room₃,hb,room₁,room₂,hC,hG⟩ r
    (old _ rfl rfl rfl rfl rfl)

/-- Literal statement of the original upstream old-center obligation. -/
def OldCenterLemma (α γ ρ : ℝ) : Prop :=
  ∀ S : ℕ → Trial.{0} α γ, ∀ s : DotTakeover.LocalizedAncestor.Sampling.{v,0} S,
    s.ρ = ρ → ∀ (K : Laws) (C : ℝ), 0 < C → DotTakeover.LocalizedAncestor.Ordinary S K →
      GridLoss S K C → ∀ t ∈ Icc (5/4:ℝ) (3/2), ∀ y : ℝ, |y| ≤ 1 →
        ∃ L C₃ c : ℝ, 0 < L ∧ 0 < C₃ ∧ 0 < c ∧ ∀ᶠ N : ℕ in atTop,
          ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧
            ∀ᶠ n in atTop, c*N - e n ≤ atCenter (S n) L C₃ N t y

theorem old_trials (d : Data α γ) (eq : d.ρ = ρ)
    (h : OldCenterLemma.{v} α γ ρ) : OldOnTrials.{v} d := by
  intro S s hr _ _ _ _ _ K law _ grid t ht y hy
  obtain ⟨L,B,c,hL,hB,hc,go⟩ := h S s (hr.trans eq) K _ (lead_pos d.admissible)
    law grid t ht y hy
  refine ⟨L,B,c,hL,hB,hc,?_⟩
  filter_upwards [go] with N hN
  obtain ⟨e,lim,low⟩ := hN
  exact lower_of_error lim low

theorem original_log (ok : RootAux.Admissible α γ) (r : ManyLog.Return.{v} α γ ρ)
    (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G)
    (old : OldCenterLemma.{v} α γ ρ) : LogGain.{u} α γ C G :=
  trials_range ok r hk hs hs' hb room₁ room₂ room₃ C G hC hG
    (fun d eq _ _ _ _ => old_trials d eq old)

end Unified.Gain37
