import L13GDct

/- Mean-square convergence under varying heat operators and bounded
   pointwise multipliers. The state itself need not converge pathwise. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.Innovations
open OrderChain.Rank (H act)
open AnyRank.Stability (act_norm)
open AnyRank.Refinement (Random)
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
   {X Y : Random P} {C : ℝ}

lemma random_bound (hc : 0 ≤ C) (hb : ∀ᵐ ω ∂P, ‖Y ω‖ ≤ C * ‖X ω‖) :
    ‖Y‖ ≤ C * ‖X‖ := by
  have h : ‖Y‖ ≤ ‖C • X‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [Lp.coeFn_smul C X,hb] with ω h e
    rw [h,Pi.smul_apply,norm_smul,Real.norm_of_nonneg hc]
    exact e
  rwa [norm_smul,Real.norm_of_nonneg hc] at h

variable {G : ℕ → Ω → ℝ → ℝ} {g : Ω → ℝ → ℝ} {S T : ℕ → H →L[ℝ] H}
  {x z : ℕ → Random P}

theorem random_limit (hc : 0 ≤ C)
    (hm : ∀ n, Measurable (Function.uncurry (G n))) (hm' : ∀ ω, Measurable (g ω))
    (hb : ∀ n ω y, |G n ω y| ≤ C) (hb' : ∀ ω y, |g ω y| ≤ C)
    (hs : ∀ n v, ‖S n v‖ ≤ ‖v‖) (ht : ∀ n v, ‖T n v‖ ≤ ‖v‖)
    (hh : ∀ v, Tendsto (fun n => ‖S n v - T n v‖) atTop (𝓝 0))
    (hg : ∀ᵐ ω ∂P, ∀ᵐ y ∂volume, Tendsto (fun n => G n ω y) atTop (𝓝 (g ω y)))
    (hx : Tendsto x atTop (𝓝 X))
    (hz : ∀ n, ∀ᵐ ω ∂P, z n ω = S n (act (G n ω) (x n ω)) - T n (act (g ω) (X ω))) :
    Tendsto (fun n => ‖z n‖) atTop (𝓝 0) := by
  have hG (n) (ω) : Measurable (G n ω) := (hm n).comp (measurable_const.prodMk measurable_id)
  let d := fun n => x n - X
  let w := fun n ω => S n (act (G n ω) (d n ω))
  have hw (n) : MemLp (w n) 2 P := by
    have ha : Measurable (w n) := (S n).continuous.measurable.comp
      (OrderChain.Spatial.measurable_act (hm n) hc (hb n) (Lp.stronglyMeasurable (d n)).measurable)
    exact (Lp.memLp (d n)).of_le_mul (c:=C) ha.aestronglyMeasurable
      (ae_of_all _ fun ω => (hs n _).trans (act_norm (hG n ω) hc (hb n ω) _))
  let W := fun n => (hw n).toLp _
  have hw' (n) : ‖W n‖ ≤ C * ‖d n‖ := by
    apply random_bound hc
    filter_upwards [(hw n).coeFn_toLp] with ω hω
    change ‖(hw n).toLp _ ω‖ ≤ _
    rw [hω]
    exact (hs n _).trans (act_norm (hG n ω) hc (hb n ω) _)
  have hd : Tendsto (fun n => C * ‖d n‖) atTop (𝓝 0) := by
    have h := (hx.sub_const X).norm.const_mul C
    rw [sub_self,norm_zero,mul_zero] at h
    exact h
  have hw₀ := squeeze_zero (fun n => norm_nonneg (W n)) hw' hd
  have he (n) : ∀ᵐ ω ∂P, (z n - W n) ω =
      S n (act (G n ω) (X ω)) - T n (act (g ω) (X ω)) := by
    filter_upwards [Lp.coeFn_sub (z n) (W n),hz n,(hw n).coeFn_toLp,Lp.coeFn_sub (x n) X]
      with ω hu hv hq hr
    have he : W n ω = S n (act (G n ω) (x n ω)) - S n (act (G n ω) (X ω)) := by
      refine hq.trans ?_
      change S n (act (G n ω) ((x n-X) ω)) = _
      rw [hr,Pi.sub_apply]
      let A := OrderChain.Spatial.linear (hG n ω) (hb n ω)
      exact (congrArg (S n) (map_sub A (x n ω) (X ω))).trans (map_sub (S n) _ _)
    rw [hu,Pi.sub_apply,hv,he]
    abel
  have hw₁ : Tendsto (fun n => ‖z n - W n‖) atTop (𝓝 0) := by
    apply dominated _ X (C+C)
    · intro n
      filter_upwards [he n] with ω hw
      rw [hw,add_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((hs n _).trans
        (act_norm (hG n ω) hc (hb n ω) _)) ((ht n _).trans (act_norm (hm' ω) hc (hb' ω) _)))
    filter_upwards [ae_all_iff.mpr he,hg] with ω hw hω
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have h₁ := multiplier_limit (fun n => hG n ω) (hm' ω) (fun n => hb n ω)
      (hb' ω) hω (X ω)
    have h₂ := h₁.add (hh (act (g ω) (X ω)))
    rw [zero_add] at h₂
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h₂
    rw [hw n]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (S n (act (g ω) (X ω))) _).trans ?_
    rw [← map_sub]
    exact add_le_add (hs n _) le_rfl
  have ht' := hw₁.add hw₀
  rw [zero_add] at ht'
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    simpa only [sub_add_cancel] using norm_add_le (z n - W n) (W n)) ht'

end AnyRank.Innovations
#check AnyRank.Innovations.random_limit
#print axioms AnyRank.Innovations.random_limit
