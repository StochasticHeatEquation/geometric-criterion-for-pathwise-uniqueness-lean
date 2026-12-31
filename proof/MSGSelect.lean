import MSGActual
import Unified.VisitPair.FirstReadout46

/- Use L52's sequence_for_window on the already selected W. A second
   independent choice of first-window constants would change the event
   seen by the upper estimates. The two original lists, the additional
   requests and all terminal readouts below concern a single sequence. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open ManyLog (Data Windows Errors Sampling MaxSmall Small band)
open G23.Sampling (Profile rate)
universe w
variable {α γ : ℝ}
set_option maxHeartbeats 1500000

open VisitPair.FirstSampling (FirstAt FirstRate TerminalReading sequence_for_window same_pair_readout)
open ManyLog (cap LogGain)
variable (d : Data α γ) (W : Windows) (e : Errors.{w} α γ W)

/-- Every field is an output of the selection. The extra profiles are
chosen before the countersequence. The terminal reading for each positive
exponent is uniform over the entire selected sequence. -/
structure Selected (extra : ℕ → List Profile.{w+1}) (p : ℕ → ManyLog.Pair.{w} α γ) : Prop where
  sampling : Sampling d p cap
  tail : MaxSmall p
  firstAt : ∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (W.u i)
    W.H W.C₂ W.first W.C₀ (rate n*(p n).m)
  firstRate : ∀ i, FirstRate p (W.u i) W.H W.C₂ W.first W.C₀
  many : ∀ N, Small p (e.many d N)
  upper : ∀ i, Small p (e.upper d i)
  other : ∀ i, Small p (extra i)
  reading : ∀ s : ℝ, 0 < s → ∃ B : ℝ, 0 < B ∧ ∀ n, TerminalReading (p n) s B
  observed : ∀ I : Finset ℕ, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
    ∀ n, ∀ i ∈ I, W.first * FirstSampling.ancestor (p n) (ManyLog.h i)
      (W.u i) W.H W.C₂ - r n ≤ FirstSampling.observed (p n)
        (ManyLog.h i) (W.u i) W.H W.c₀ W.C₀

theorem select_fixed_window
    (one : FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀)
    (extra : ℕ → List Profile.{w+1}) (fail : ¬ LogGain.{w} α γ d.C d.G) :
    ∃ p : ℕ → ManyLog.Pair.{w} α γ, Selected d W e extra p := by
  let lists := fun i => e.both d i ++ extra i
  have hD : 1 ≤ W.D := by linarith [W.H_large,W.D_large]
  obtain ⟨p,sp,tail,all,first,fr,obs⟩ :=
    sequence_for_window d W.H_large W.first_pos W.C₀_pos one hD lists fail
  have hb (i : ℕ) : Small p (e.both d i) :=
    (all i).restrict fun _ h => List.mem_append.mpr (.inl h)
  have hm (i : ℕ) : Small p (e.many d i) :=
    (hb i).restrict fun _ h => List.mem_append.mpr (.inl h)
  have hu (i : ℕ) : Small p (e.upper d i) :=
    (hb i).restrict fun _ h => List.mem_append.mpr (.inr h)
  have hx (i : ℕ) : Small p (extra i) :=
    (all i).restrict fun _ h => List.mem_append.mpr (.inr h)
  refine ⟨p,sp,tail,first,fr,hm,hu,hx,?_,obs⟩
  intro s hs
  obtain ⟨B,hB,read⟩ := same_pair_readout.{w} d.admissible s hs
  exact ⟨B,hB,fun n => read (p n)⟩

end Unified.ManySamples
