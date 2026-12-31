import MSGMaster
import Unified.DotTakeover.BiasedHitSelected

/- These estimates are applied to a sequence supplied by the caller.
   No new choice of a path, mass, threshold or driver is made here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open ManyLog (Pair Data Windows Errors)
open DotTakeover.JointSampling
  (SelectedShortRate SelectedAncestorRate SelectedHitRate selected_biased_hit_low_mass)
open G23.Sampling (Profile)
universe w
variable {α γ : ℝ} {d : Data α γ} {W : Windows} {e : Errors.{w} α γ W}
    {extra : ℕ → List Profile.{w+1}} {p : ℕ → Pair.{w} α γ} {c : ℝ}
set_option maxHeartbeats 1200000

/-- L49 on the literal mesh and actual mass of L53's physical sequence.
The time, center and adapted-event quantifiers occur inside SelectedHitRate. -/
theorem hit_on_master (many : ManyLog.Many d W e c) (sel : Selected d W e extra p)
    (short : SelectedShortRate d.admissible p W.D.toNNReal d.b W.R)
    (anc : SelectedAncestorRate p) :
    SelectedHitRate d.admissible p W.D.toNNReal d.b W.R ∧
    Native.OldOnSequence p ∧ SameEvent.upperValue d W p = W.values d p ∧
    ∀ᶠ N : ℕ in atTop, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
        ((W.J d i:ℝ)*W.η d i)⁻¹ *
          ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) := by
  have hD : 4 ≤ W.D.toNNReal := by
    norm_num
    linarith [W.H_large,W.D_large]
  refine ⟨selected_biased_hit_low_mass d.admissible p hD short,
    Native.old_on_sequence d p sel.sampling anc, SameEvent.values d W p,?_⟩
  filter_upwards [many] with N bound
  exact positive_loss (bound p ManyLog.cap sel.sampling sel.tail (sel.many N))

end Unified.ManySamples
