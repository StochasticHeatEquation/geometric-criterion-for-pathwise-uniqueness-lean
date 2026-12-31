import Unified.TailLift

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail

variable {Ω E : Type*} [NormedAddCommGroup E] {M : ℝ≥0 → Ω → E}
    {r : ℝ≥0} {d : ℕ → ℝ≥0}

/-- For every fixed observation time strictly after the starting time, the
increment is eventually among the increments used by the shifted maximum. -/
theorem maximum_le_liminf (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (T : ℝ≥0) (ω : Ω) (hd : ∀ n, r ≤ d n) (ht : Tendsto d atTop (𝓝 r)) :
    maximum r T M ω ≤ liminf (fun n => maximum (d n) T M ω) atTop := by
  have hm : Tendsto (fun n => M (d n) ω) atTop (𝓝 (M r ω)) :=
    (continuousWithinAt_Ioi_iff_Ici.mp ((hc ω).isRightContinuous r)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall hd⟩)
  refine iSup₂_le fun s hs => ?_
  rcases hs.1.eq_or_lt with he | h
  · subst s
    simp
  have hx : Tendsto (fun n => ‖M s.toNNReal ω - M (d n) ω‖ₑ) atTop
      (𝓝 ‖M s.toNNReal ω - M r ω‖ₑ) :=
    (tendsto_const_nhds.sub hm).eNorm
  refine hx.liminf_eq.symm.le.trans (liminf_le_liminf ?_)
  filter_upwards [((NNReal.continuous_coe.tendsto _).comp ht).eventually
    (gt_mem_nhds h)] with n hn
  exact le_iSup₂_of_le s ⟨le_of_lt hn,hs.2⟩ le_rfl

theorem maximum_rpow_le_liminf (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (T : ℝ≥0) (ω : Ω) (hd : ∀ n, r ≤ d n) (ht : Tendsto d atTop (𝓝 r))
    {q : ℝ} (hq : 0 < q) :
    maximum r T M ω ^ q ≤ liminf (fun n => maximum (d n) T M ω ^ q) atTop := by
  have hmono : Monotone (fun z : ℝ≥0∞ => z ^ q) :=
    fun _ _ h => ENNReal.rpow_le_rpow h hq.le
  exact (hmono (maximum_le_liminf hc T ω hd ht)).trans_eq
    (hmono.map_liminf_of_continuousAt _ ENNReal.continuous_rpow_const.continuousAt)

theorem eventually_lt_maximum (hc : ∀ ω, IsCadlag (fun t => M t ω))
    (T : ℝ≥0) (ω : Ω) (hd : ∀ n, r ≤ d n) (ht : Tendsto d atTop (𝓝 r))
    {l : ℝ≥0∞} (hl : l < maximum r T M ω) :
    ∀ᶠ n in atTop, l < maximum (d n) T M ω :=
  eventually_lt_of_lt_liminf (hl.trans_le (maximum_le_liminf hc T ω hd ht))

end Unified.Tail
#print axioms Unified.Tail.maximum_le_liminf
#print axioms Unified.Tail.maximum_rpow_le_liminf
#print axioms Unified.Tail.eventually_lt_maximum
