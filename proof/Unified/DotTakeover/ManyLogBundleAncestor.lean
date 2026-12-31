import Unified.DotTakeover.ManyLogBundle
import Unified.DotTakeover.JointSamplingAncestorFirst14

/-! Choose the original physical pair once by the actual triple
(first/short/ancestor) cofinal selector. Then derive the original
sample-upper and occupation conclusions on that SAME p, with the SAME
Windows constants and actual strict spectral witness. Neither the
ancestor nor log-gain arithmetic is reconstructed here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Local16
open scoped NNReal ENNReal Topology
namespace Unified.DotTakeover.ManyLogBundle
open Unified.ManyLog (Data Windows Pair Sampling Upper LogGain cap)
open Unified.VisitPair Unified.VisitPair.FirstSampling
open Unified.DotTakeover.JointSampling (SelectedShortRate SelectedAncestorRate first_short_ancestor_from_failure)
open Unified.DotTakeover.ManyLogProjection (D_large4)
open G23.Sampling
universe u v
set_option maxHeartbeats 1600000

/-- Same original physical contradiction sequence, first constants
chosen before the windows, arbitrary other profiles preserved. Every
first/ancestor output of the actual L01 selector is retained; the
sample-upper and occupation implications now hold on that very same p.
The physical carrier universe u and actual power-witness universe v
remain completely arbitrary. -/
theorem first_short_ancestor_upper_occupation_from_failure {α γ H : ℝ}
    (d : Data α γ) (hH : 32≤H) (C₂ : ℝ)
    {Kp : Unified.Local17.Physical.Law} {Hp : FiniteMeasure ℝ→ℝ} {Gp : Measure ℝ→ℝ}
    (wp : SHEUnified.Group12.PaperWitness.{v} α γ Kp d.ρ Hp Gp) :
    ∃ c C : ℝ, 0<c ∧ 0<C ∧ FirstWindow.{u} α γ H C₂ c C ∧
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
        SelectedAncestorRate p ∧ Upper (w.values d p) ∧ OccupationBound d w p := by
  obtain ⟨c,C,hc,hC,win,select⟩ := first_short_ancestor_from_failure.{u} d hH C₂
  refine ⟨c,C,hc,hC,win,?_⟩
  intro w hHw hC₂w hfirst hCw extra fail
  obtain ⟨p,sample,tail,other,first,ord,obs,short,anc⟩ :=
    select w.D.toNNReal (D_large4 w) d.b w.R d.b_pos w.R_large extra fail
  have hD : (w.D.toNNReal:ℝ)=w.D := Real.coe_toNNReal _ w.D_pos.le
  have first' : ∀ n, ∀ i≤n, FirstAt.{u} (p n).coef γ (_root_.Unified.ManyLog.unitTime w.D i)
        w.H w.C₂ w.first w.C₀ (rate n*(p n).m) := by
    simpa only [hD,hHw,hC₂w,hfirst,hCw] using first
  have ord' : ∀ i, FirstRate p (_root_.Unified.ManyLog.unitTime w.D i)
      w.H w.C₂ w.first w.C₀ := by
    simpa only [hD,hHw,hC₂w,hfirst,hCw] using ord
  have obs' : ∀ I : Finset ℕ, ∃ r : ℕ→ℝ, (∀ n, 0≤r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ n, ∀ i∈I, w.first * ancestor (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime w.D i) w.H w.C₂ - r n ≤
        observed (p n) (ManyLog.h i) (_root_.Unified.ManyLog.unitTime w.D i) w.H w.c₀ w.C₀ := by
    simpa only [hD,hHw,hC₂w,hfirst,hCw,Windows.c₀] using obs
  obtain ⟨upper,occ⟩ := same_pair_upper_occupation d w p sample short wp
  exact ⟨p,sample,tail,other,first',ord',obs',short,anc,upper,occ⟩

end Unified.DotTakeover.ManyLogBundle
#print axioms Unified.DotTakeover.ManyLogBundle.first_short_ancestor_upper_occupation_from_failure

