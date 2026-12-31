import Unified.Gain37.Projected

/-! Numerical assembler. L53 supplies both physical comparisons and B106
the actual upper projection. The finite lists below contain no upper
profile. At every chosen q the two bounds use the identical w q and p. -/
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

/-- No ancestor hypothesis is used here. The literal projection on the
one selected sequence rules out positive-volume old centers. -/
theorem projected_failure (d : Data α γ) (wp : PaperWitness.{v} α γ K d.ρ F A)
    (extra : ℕ → List Profile.{1}) (fail : ¬ LogGain.{u} α γ d.C d.G) :
    ∃ p : ℕ → Pair.{0} α γ, Sampling d p cap ∧ MaxSmall p ∧
      (∀ N, Terminals (lead d.admissible) N p) ∧ (∀ j, Small p (extra j)) ∧
      ∀ᵐ z ∂domain 1, ¬ AtCenter p z.1 z.2 := by
  obtain ⟨H,D,hH,hD,choose⟩ := options d
  choose W wH wD wL wC one err using choose
  let e := fun q => Classical.choice (err q)
  let lists := fun j : ℕ => extra j ++ (e j.unpair.1).many d j.unpair.2
  obtain ⟨p,hp,tail,paid,raw⟩ := all_windows d W one lists fail
  have lower (q N : ℕ) : Small p ((e q).many d N) := by
    have h := paid (Nat.pair q N)
    simp only [lists,Nat.unpair_pair] at h
    exact h.restrict (fun _ hx => List.mem_append.mpr (.inr hx))
  refine ⟨p,hp,tail,?_,fun j => (paid j).restrict (fun _ hx => List.mem_append.mpr (.inl hx)),?_⟩
  · intro N
    rw [← wL 0]
    exact terminals (lower 0 N)
  by_contra seen
  obtain ⟨q,a,ha,anc⟩ := selected_ancestors (p:=p) seen hH hD
  have lo := along d (W q) (e q) (one q) tail (lower q) (a:=a)
    (by rw [wH q,wD q,wC q]; exact anc)
  have up := projected_upper d wp (W q) p hp (raw q)
  exact incompatible (x:=(W q).values d p)
    (mul_pos (mul_pos (W q).second_pos (W q).first_pos) ha) lo up

theorem projected_log (d : Data α γ) (wp : PaperWitness.{v} α γ K d.ρ F A)
    (old : SelectedCenters d) : LogGain.{u} α γ d.C d.G := by
  obtain ⟨extra,h⟩ := old
  by_contra fail
  obtain ⟨p,hp,tail,term,other,zero⟩ := projected_failure d wp extra fail
  exact h p hp tail term other zero

theorem projected_original (d : Data α γ) (wp : PaperWitness.{v} α γ K d.ρ F A)
    (old : OldOnTrials.{0} d) : LogGain.{u} α γ d.C d.G :=
  projected_log d wp (selected_of_pointwise d (trials_pointwise d (paper_return wp) old))

theorem projected_range (ok : RootAux.Admissible α γ)
    (wp : PaperWitness.{v} α γ K ρ F A) (hk : powerIndex α γ + ρ < 1)
    (hs : 0 < σ) (hs' : σ < ρ) (hb : 0 < b)
    (room₁ : 0 < b/exponentA α γ - exponentA α γ - 1 + σ)
    (room₂ : 0 < 1/2 - b*(1-1/exponentA α γ))
    (room₃ : 2*σ + powerIndex α γ/2 < 1)
    (C G : ℝ) (hC : 0 < C) (hG : 0 < G)
    (old : OldCenterLemma.{0} α γ ρ) : LogGain.{u} α γ C G := by
  let d : Data α γ :=
    ⟨ρ,σ,b,C,G,ok,wp.2.2.2.1.1.1,wp.2.2.2.1.1.2,hk,hs,hs',room₃,hb,room₁,room₂,hC,hG⟩
  exact projected_original d wp (old_trials d rfl old)

/-- Keep the L17 or L22 witness and all mass cutoffs in place.
The exponent-room implications are separate from the old-center input. -/
theorem projected_unit (ok : RootAux.Admissible α γ) (wp : PaperWitness.{v} α γ K ρ F A)
    (large : 3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ ≤ ρ)
    (mid : Real.sqrt (3/2) - 1/2 < powerIndex α γ → powerIndex α γ < 3/4 →
      9*powerIndex α γ - 13/2 ≤ ρ)
    (old : ∀ d : Data α γ, d.ρ = ρ → SelectedCenters d) :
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
  exact projected_log d wp (old d rfl)

theorem projected_callback (ok : RootAux.Admissible α γ)
    (wp : PaperWitness.{v} α γ K ρ F A)
    (quant : Quantitative α γ ρ) (old : OldCenterLemma.{0} α γ ρ) :
    powerIndex α γ + ρ < 1 → Endpoint.{u} α γ := by
  intro hk
  obtain ⟨jl,ju⟩ := quant_range ok wp.2.2.2.1.1.1 hk
  obtain ⟨big,mid⟩ := quant ok.lower ok.upper jl ju
  refine projected_unit ok wp (fun l h => (big l h).le)
    (fun l h => (mid l.le h.le).le) ?_ hk
  intro d eq
  apply selected_of_pointwise d
  exact trials_pointwise d (eq.symm ▸ paper_return wp) (old_trials d eq old)

/-- The version requested by the detection and success-transfer consumers. -/
theorem detection_input (ok : RootAux.Admissible α γ) (wp : PaperWitness.{v} α γ K ρ F A)
    (hk : powerIndex α γ + ρ < 1) (quant : Quantitative α γ ρ)
    (old : OldCenterLemma.{0} α γ ρ) :
    Endpoint.{0} α γ :=
  projected_callback ok wp quant old hk

end Unified.Gain37
