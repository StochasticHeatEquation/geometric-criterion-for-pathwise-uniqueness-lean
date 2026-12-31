import Unified.DotTakeover.ManyLogBundleHitFixed
import Unified.DotTakeover.EarlyWindowSamePair

/-! Append the early bound to the unchanged B106 R3 witness. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.ManyLogBundle
open Unified.ManyLog (Data Windows Pair Sampling Upper LogGain cap)
open Unified.VisitPair Unified.VisitPair.FirstSampling
open Unified.DotTakeover.JointSampling (SelectedShortRate SelectedAncestorRate FixedSelectedShortRate FixedPairHitOscillation)
open Unified.DotTakeover.EarlyWindow.ActualPair (same_pair_early UniformEarly EarlyBound)
open G23.Sampling
universe u v
set_option maxHeartbeats 1600000

/-- Preserve the R3 selector with L52's first window, the exact first rate
and every additional profile. Choose M before w, extra and p. In particular,
the choice does not depend on the sampling grid. No second subsequence
or diagonal argument is needed. -/
theorem fixed_first_short_ancestor_upper_occupation_hit_early_from_failure {α γ : ℝ}
    (d : Data α γ)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} α γ Kp d.ρ Hp Gp) :
    ∃ Cs Ct : ℝ, 1≤Cs ∧ 1≤Ct ∧
    ∀ H : ℝ, 32≤H → ∀ C₂ : ℝ,
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ FirstWindow.{u} α γ H C₂ c C ∧
      ∃ M : ℝ, 0 ≤ M ∧ UniformEarly.{u} d H (c/2) C M ∧
      ∀ w : Windows, w.H=H → w.C₂=C₂ → w.first=c → w.C₀=C →
      ∀ (extra : ℕ→List Profile.{u+1}), ¬LogGain.{u} α γ d.C d.G →
      ∃ p : ℕ→Pair.{u} α γ,
        Sampling d p cap ∧ ManyLog.MaxSmall p ∧
        (∀ i, ManyLog.Small p (extra i)) ∧
        (∀ n, ∀ i≤n, FirstAt.{u} (p n).coef γ (_root_.Unified.ManyLog.unitTime w.D i)
          w.H w.C₂ w.first w.C₀ (rate n*(p n).m)) ∧
        (∀ i, FirstRate p (_root_.Unified.ManyLog.unitTime w.D i) w.H w.C₂ w.first w.C₀) ∧
        (∀ I : Finset ℕ, ∃ r : ℕ→ℝ, (∀ n, 0≤r n) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n, ∀ i∈I, w.first * ancestor (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime w.D i) w.H w.C₂ - r n ≤
            observed (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime w.D i) w.H w.c₀ w.C₀) ∧
        SelectedShortRate d.admissible p w.D.toNNReal d.b w.R ∧
        SelectedAncestorRate p ∧ Upper (w.values d p) ∧ OccupationBound d w p ∧
        FixedSelectedShortRate d.admissible p w.D.toNNReal d.b w.R Cs ∧
        FixedPairHitOscillation p w.D.toNNReal d.b w.R Cs Ct ∧
        EarlyBound d w p M := by
  obtain ⟨Cs,Ct,hCs,hCt,bundle⟩ :=
    fixed_first_short_ancestor_upper_occupation_hit_from_failure.{u,v} d wp
  refine ⟨Cs,Ct,hCs,hCt,?_⟩
  intro H hH C₂
  obtain ⟨c,C,hc,hC,win,select⟩ := bundle H hH C₂
  obtain ⟨M,hM,early⟩ := same_pair_early.{u,v} d wp (H:=H) (c:=c/2) (by linarith) (by positivity) hC
  refine ⟨c,C,hc,hC,win,M,hM,early,?_⟩
  intro w hw hw₂ hfirst hCw extra fail
  obtain ⟨p,sample,tail,other,first,ord,obs,short,anc,upper,occ,fs,hit⟩ :=
    select w hw hw₂ hfirst hCw extra fail
  have same : UniformEarly.{u} d w.H w.c₀ w.C₀ M := by
    rw [Windows.c₀,hw,hfirst,hCw]
    exact early
  exact ⟨p,sample,tail,other,first,ord,obs,short,anc,upper,occ,fs,hit,
    same.specialize p sample⟩

end Unified.DotTakeover.ManyLogBundle
#print axioms Unified.DotTakeover.ManyLogBundle.fixed_first_short_ancestor_upper_occupation_hit_early_from_failure
