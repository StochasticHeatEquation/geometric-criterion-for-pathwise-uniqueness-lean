import MSGComplete
import Unified.DotTakeover.JointSamplingAncestorFirst14

/- The window and error list precede the single L01/B106 choice.
   The first theorem accepts a pair that the caller already has.
   The second invokes the existing joint selector just once. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open VisitPair
open VisitPair.FirstSampling (FirstAt FirstRate sampled_observations same_pair_readout)
open ManyLog (Pair Data Windows Sampling MaxSmall Small Errors cap cap_lim LogGain)
open DotTakeover.JointSampling (SelectedShortRate SelectedAncestorRate sequence_for_window_short_ancestor)
open G23.Sampling (Profile rate)
universe w
variable {α γ L : ℝ} (d : Data α γ)
set_option maxHeartbeats 2000000

theorem master_readout (W : Windows) (E : Errors.{w} α γ W)
    (extra : ℕ → List Profile.{w+1}) (p : ℕ → Pair.{w} α γ)
    (sp : Sampling d p cap) (tail : MaxSmall p)
    (paid : ∀ i, Small p ((E.both d i) ++ extra i))
    (first : ∀ n, ∀ i ≤ n, FirstAt.{w} (p n).coef γ (W.u i) W.H W.C₂ W.first W.C₀
      (rate n * (p n).m))
    (fr : ∀ i, FirstRate p (W.u i) W.H W.C₂ W.first W.C₀) :
    Selected d W E extra p := by
  have both (i : ℕ) : Small p (E.both d i) :=
    (paid i).restrict fun _ h => List.mem_append.mpr (.inl h)
  have hD : 1 ≤ W.D := by linarith [W.H_large,W.D_large]
  refine ⟨sp,tail,first,fr,
    fun i => (both i).restrict fun _ h => List.mem_append.mpr (.inl h),
    fun i => (both i).restrict fun _ h => List.mem_append.mpr (.inr h),
    fun i => (paid i).restrict fun _ h => List.mem_append.mpr (.inr h),?_,
    sampled_observations W.H_large W.first_pos W.C₀_pos hD p d.admissible
      cap_lim sp.mass sp.low first⟩
  intro s hs
  obtain ⟨B,hB,read⟩ := same_pair_readout.{w} d.admissible s hs
  exact ⟨B,hB,fun n => read (p n)⟩

/-- The uniform lower bound and both physical rate families are returned
for one sequence. Extra ordinary requests can be fixed by the caller. -/
theorem many_samples_master (hL : 0 < L) (sh : ShortBalls.{w} α γ L) :
    ∃ W : Windows, W.lap = L ∧ W.c₀ = W.first/2 ∧ 0 < W.c₀ ∧
    FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
    SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
    ∃ e : Errors.{w} α γ W, ∃ c : ℝ, 0 < c ∧ ManyLog.Many d W e c ∧
    ∃ N₀ : ℕ, (∀ N ≥ N₀, ∀ i ∈ Finset.Icc ((N+1)/2) N, 1 ≤ W.J d i) ∧
      ∀ extra : ℕ → List Profile.{w+1}, ¬ LogGain.{w} α γ d.C d.G →
      ∃ p : ℕ → Pair.{w} α γ, Selected d W e extra p ∧
        SelectedShortRate d.admissible p W.D.toNNReal d.b W.R ∧
        SelectedAncestorRate p ∧ Native.OldOnSequence p ∧
        SameEvent.upperValue d W p = W.values d p ∧
        ∀ N ≥ N₀, ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
          ∀ n, c*N - r n ≤ ∑ i ∈ Finset.Icc ((N+1)/2) N,
            ((W.J d i:ℝ)*W.η d i)⁻¹ *
              ∑ l ∈ Finset.range (W.J d i), Windows.bracket (p n) (W.S d (p n) i l) := by
  obtain ⟨W,hW,half,hc₀,one,two,e,c,hc,many,same,grids⟩ := shared_grid_actual.{w} d hL sh
  obtain ⟨N₀,start⟩ := eventually_atTop.1 (grids.and many)
  refine ⟨W,hW,half,hc₀,one,two,e,c,hc,many,N₀,fun N hN => (start N hN).1.1,?_⟩
  intro extra fail
  have four : 4 ≤ W.D := by linarith [W.H_large,W.D_large]
  have coe : (W.D.toNNReal : ℝ) = W.D := Real.coe_toNNReal _ (by linarith)
  have hD : 4 ≤ W.D.toNNReal := by
    norm_num
    exact four
  obtain ⟨p,sp,tail,paid,first,fr,_,short,anc⟩ :=
    sequence_for_window_short_ancestor d W.H_large W.first_pos W.C₀_pos one
      W.D.toNNReal hD d.b_pos W.R_large (fun i => e.both d i ++ extra i) fail
  rw [coe] at first fr
  have sel := master_readout d W e extra p sp tail paid first fr
  refine ⟨p,sel,short,anc,Native.old_on_sequence d p sp anc,same p,?_⟩
  intro N hN
  exact positive_loss ((start N hN).2 p cap sel.sampling sel.tail (sel.many N))

end Unified.ManySamples
