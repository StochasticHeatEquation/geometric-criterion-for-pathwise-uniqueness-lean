import Unified.Laplace30.Pass34Site

/-! Arbitrary pairs of cell masses on the original driver. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix
namespace Unified.Laplace30.DualOrder.Pass
open Local16.Strong (Fixed)
open Local16.RootAux (Admissible)
open Local16.ClockRoot (Driver)
open Theory12 (sites seed SiteEquation zeroOutside cellMeasure)
open Theory12.DC30 (horizon horizon_pos horizon_cofinal)
open Unified.Laplace30.DualOrder.Lattice (Profile cone vector_mem)
set_option maxHeartbeats 460000
universe u v
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Λ : Type v} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {G : Filtration ℝ≥0 l} [G.IsComplete Q] [G.IsRightContinuous]
    {α γ : ℝ} {d : Driver P F α} {b : Fixed α} {a : Admissible α γ}
    {Y : GridFamily Ω} {k : ℕ} {x y : Theory11.State (domain k)}
    {X Z : Ω → Theory11.Path (domain k)}

open Theory12.DC30 (meshDiff massPair sitesMeasure sites_read white_covariance)

omit [F.IsComplete P] in
theorem relabel {W : WhiteNoise P F} {ρ σ : Measure ℝ} {n : ℕ}
    {ξ γ T : ℝ} {U J : SiteField Ω n}
    (h : SiteEquation W ρ T ξ γ U J) (e : seed n ρ = seed n σ) :
    SiteEquation W σ T ξ γ U J := by
  refine ⟨h.adapted,h.cont,h.integral,?_⟩
  filter_upwards [h.equation] with ω hw t ht i
  rw [← e]
  exact hw t ht i

theorem cell_bound (m₀ ν : Theory11.State (domain k)) (hm : 0 ≤ m₀) (hn : 0 ≤ ν)
    (h : Solves (fun i => (m₀ i + ν i)/mesh k) X d b a)
    (h' : Solves (fun i => m₀ i/mesh k) Z d b a)
    (t : ℝ≥0) (g : Theory11.State (domain k)) (hg : ∀ i, 0 ≤ g i)
    (ψ : Theory11.State (domain k) → ℝ)
    (hψ : Measurable ψ) (hd : Antitone ψ) (hp : ∀ x, 0 ≤ ψ x)
    (hc : ∃ C : ℝ, ∀ x, ψ x ≤ C) :
    Integrable (fun ω => meshDiff g (X ω t) (Z ω t) * ψ (Z ω t)) P ∧
    (∫ ω, meshDiff g (X ω t) (Z ω t) * ψ (Z ω t) ∂P) ≤
      massPair t ν g * ∫ ω, ψ (Z ω t) ∂P := by
  obtain ⟨C,hC⟩ := hc
  have hr (x) : ‖ψ x‖ ≤ C := (Real.norm_of_nonneg (hp x)).trans_le (hC x)
  have hk : 0 < k + 2 := Nat.succ_pos _
  cases d with
  | white W =>
    obtain ⟨ρ,J,hρ,f⟩ := h
    obtain ⟨σ,K,hσ,f'⟩ := h'
    have := Theory12.DC30.sites_finite m₀
    have := Theory12.DC30.sites_finite ν
    have ex : seed (k+2) ρ = seed (k+2) (sitesMeasure m₀ + sitesMeasure ν) := by
      rw [hρ]
      funext i
      unfold seed
      rw [measureReal_add_apply,sites_read hk hm,sites_read hk hn]
    have ez : seed (k+2) σ = seed (k+2) (sitesMeasure m₀) := by
      rw [hσ]
      funext i
      unfold seed
      rw [sites_read hk hm]
    have eq : (fun i : domain k => (sitesMeasure ν).real (Theory12.tile (k+2) i.val)) = ν :=
      funext (sites_read hk hn)
    have j := white_covariance hk b.pos ((by norm_num : (0:ℝ) ≤ 1/2).trans a.power)
      a.sub.le (fun s hs => relabel (f s hs) ex) (fun s hs => relabel (f' s hs) ez)
      t g hg hψ hd hr
    rw [eq] at j
    exact j
  | marked N =>
    exact Gap.marked_cell_masses hk (M := jumpModel b a k) rfl m₀ ν hm hn
      h h' t t g hg hψ hd hp hr

end Unified.Laplace30.DualOrder.Pass
