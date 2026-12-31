import MSGVisitPhysical
import DotL11ToVisits

/- L11 supplies its original bound on every finite set of observation
   slots, with one error function on the original regularizations. The
   application to trials below uses the existing L11.of_error proof. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open VisitPair
open ManyLog (Data Windows Sampling MaxSmall)
open DotTakeover.LocalizedAncestor.Many (OldCenterInput)
open Local16.Strong (Fixed)
open DotIntegrals.Localized (Query regularLimit)
open DotIntegrals.Localized.Link30 (PriceBound)
universe w
variable {α γ L : ℝ} (d : Data α γ)

/-- The conclusion of L11's Link30.localized, with its constants chosen
before S. PriceBound quantifies the two SchemePaths on the same driver. -/
def LocalizedIncrement (α γ H C : ℝ) : Prop :=
  ∃ (R : ℝ) (ε : ℝ≥0) (c : ℝ) (e : Set Query → Fixed α → ℝ),
    8 ≤ R ∧ 0 < ε ∧ 0 < c ∧ ∀ S : Set Query, S.Finite →
    (∀ b : Fixed α, 0 ≤ e S b) ∧ Tendsto (e S) (regularLimit α) (𝓝 0) ∧
    ∀ᶠ b in regularLimit α, PriceBound.{w} γ H C R ε c S (e S b) b

theorem localized_to_visits {H C : ℝ} (hl : LocalizedIncrement.{w} α γ H C) :
    ∃ R ε B, 8 ≤ R ∧ 0 < ε ∧ 0 < B ∧ LocalInput.{w} α γ H C R ε B := by
  obtain ⟨R,ε,c,e,hR,hε,hc,h⟩ := hl
  exact ⟨R,ε,c,hR,NNReal.coe_pos.mpr hε,hc,L11.of_error e h⟩

/-- The only upstream proofs supplied here are the original old-center
estimate and L11's finite-set localized Laplace increment. -/
theorem many_samples_from_originals (hL : 0 < L)
    (old : OldCenterInput.{w} d L)
    (localInc : ∀ᶠ H : ℝ in atTop, ∀ C : ℝ, 0 < C →
      LocalizedIncrement.{w} α γ H C) :
    ∃ W : Windows, W.lap = L ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop,
        (∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
        ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K → MaxSmall p →
          Terminals L N p → Visits d W N p →
          ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
            ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
              ((W.J d i:ℝ)*W.η d i)⁻¹ *
                ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) := by
  apply many_samples_of_old_and_localized d hL old
  filter_upwards [localInc] with H hl C hC
  exact localized_to_visits (hl C hC)

end Unified.ManySamples
