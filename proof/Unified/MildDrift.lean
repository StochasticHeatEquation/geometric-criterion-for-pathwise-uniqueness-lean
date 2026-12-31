import Unified.MildFTC

/-! Drift convergence along time partitions of a càdlàg measure path.
The only moving measure in the second term is read at a right endpoint. -/
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Mild
open Unified.Gaussian Unified.Clock

def rate (Y : Clock.Trajectory) (φ ψ : Family) (s : ℝ) :=
  1/2 * pair (Y s.toNNReal) (spaceDeriv φ s) + pair (Y s.toNNReal) (ψ s)

def Reads (T : ℝ≥0) (φ ψ : Family) (Y : Clock.Trajectory) (δ : ℝ) (d : ℝ → ℝ) :=
  ∀ s ∈ Ioc (0:ℝ) (T:ℝ), ∃ l r : ℝ≥0, l ≤ T ∧ r ≤ T ∧ (l:ℝ) ≤ s ∧ s ≤ (r:ℝ) ∧
    (r:ℝ) - (l:ℝ) ≤ δ ∧ d s =
      1/2 * pair (Y s.toNNReal) (spaceDeriv φ l) + pair (Y r) (ψ s)

variable {T : ℝ≥0} {φ ψ : Family} {C : ℝ} {Y : Clock.Trajectory}
    {δ : ℕ → ℝ} {d : ℕ → ℝ → ℝ}

private theorem lap_limit {f : Family}
    (hc : ContinuousOn (Function.uncurry f) (strip T))
    (hb : ∀ s ∈ Icc (0:ℝ) (T:ℝ), ∀ x, ‖f s x‖ ≤ C) {l : ℕ → ℝ≥0} {s : ℝ}
    (hl : ∀ n, l n ≤ T) (hleft : Tendsto (fun n ↦ (l n : ℝ)) atTop (𝓝 s))
    (hs' : s ∈ Icc (0:ℝ) (T:ℝ)) : Tendsto (fun n ↦ pair (Y s.toNNReal) (f (l n))) atTop
      (𝓝 (pair (Y s.toNNReal) (f s))) := by
    unfold pair
    refine tendsto_integral_of_dominated_convergence (F := fun n ↦ f (l n))
      (f := f s) (fun _ ↦ C)
      (fun n ↦ (section_cont hc (time_mem (hl n))).aestronglyMeasurable)
      (integrable_const C) (fun n ↦ ae_of_all _ fun x ↦ hb _ (time_mem (hl n)) x) ?_
    filter_upwards with x
    have hprod : Tendsto (fun n ↦ ((l n : ℝ),x)) atTop (𝓝[strip T] (s,x)) :=
      tendsto_nhdsWithin_iff.mpr ⟨hleft.prodMk_nhds tendsto_const_nhds,
        Eventually.of_forall fun n ↦ ⟨time_mem (hl n),mem_univ _⟩⟩
    exact (hc (s,x) ⟨hs',mem_univ _⟩).tendsto.comp hprod

theorem reads_limit (h : Regular T φ ψ C) (hy : IsCadlag Y)
    (hd : Tendsto δ atTop (𝓝 0)) (hr : ∀ n, Reads T φ ψ Y (δ n) (d n))
    {s : ℝ} (hs : s ∈ Ioc (0:ℝ) (T:ℝ)) :
    Tendsto (fun n ↦ d n s) atTop (𝓝 (rate Y φ ψ s)) := by
  choose l r hl _hr hls hsr hδ he using fun n ↦ hr n s hs
  have hs' := Ioc_subset_Icc_self hs
  have hleft : Tendsto (fun n ↦ (l n : ℝ)) atTop (𝓝 s) := by
    have hh := (tendsto_const_nhds (x := s)).sub hd
    rw [sub_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds
      (fun n ↦ by dsimp; linarith [hsr n,hδ n]) hls
  have hright : Tendsto r atTop (𝓝[≥] s.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨NNReal.tendsto_coe.mp ?_,
      Eventually.of_forall fun n ↦ Real.toNNReal_le_iff_le_coe.mpr (hsr n)⟩
    rw [Real.coe_toNNReal _ hs.1.le]
    have hh := (tendsto_const_nhds (x := s)).add hd
    rw [add_zero] at hh
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh hsr
      (fun n ↦ by dsimp; linarith [hls n,hδ n])
  have hy' := (continuousWithinAt_Ioi_iff_Ici.mp (hy.isRightContinuous _)).tendsto.comp hright
  have hp := FiniteMeasure.tendsto_integral_of_continuous_of_norm_le C
    (section_cont h.dt hs') (fun x ↦ (h.bound s hs' x).2.1) hy'
  have hq := lap_limit (Y := Y) h.lap (fun s hs x ↦ (h.bound s hs x).2.2) hl hleft hs'
  exact ((hq.const_mul (1/2:ℝ)).add hp).congr' (Eventually.of_forall fun n ↦ (he n).symm)

theorem drift_limit (h : Regular T φ ψ C) (hy : IsCadlag Y)
    (hd : Tendsto δ atTop (𝓝 0))
    (hi : ∀ n, IntegrableOn (d n) (Ioc (0:ℝ) (T:ℝ)) volume)
    (hr : ∀ n, Reads T φ ψ Y (δ n) (d n)) :
    IntegrableOn (rate Y φ ψ) (Ioc (0:ℝ) (T:ℝ)) volume ∧
    Tendsto (fun n => ∫ s in Ioc (0:ℝ) (T:ℝ), d n s) atTop
      (𝓝 (∫ s in Ioc (0:ℝ) (T:ℝ), rate Y φ ψ s)) := by
  obtain ⟨L,hL⟩ := below_some_level hy T
  let K := ‖(1/2:ℝ)‖ * (C * L) + C * L
  let M := volume.restrict (Ioc (0:ℝ) (T:ℝ))
  have hb (n : ℕ) : ∀ᵐ s ∂M, ‖d n s‖ ≤ K := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    obtain ⟨l,r,hl,hr',_,_,_,he⟩ := hr n s hs
    rw [he]
    have ht := Real.toNNReal_le_iff_le_coe.mpr hs.2
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left
        ((pairing_bound (fun x ↦ (h.bound _ (time_mem hl) x).2.2) _).trans
          (mul_le_mul_of_nonneg_left (hL _ ⟨bot_le,ht⟩).le h.pos)) (norm_nonneg _)
    · exact (pairing_bound (fun x ↦ (h.bound _ (Ioc_subset_Icc_self hs) x).2.1) _).trans
        (mul_le_mul_of_nonneg_left (hL _ ⟨bot_le,hr'⟩).le h.pos)
  have hm (n : ℕ) : AEStronglyMeasurable (d n) M := (hi n).aestronglyMeasurable
  have hk : Integrable (fun _ ↦ K) M := integrableOn_const measure_Ioc_lt_top.ne
  have ht : ∀ᵐ s ∂M, Tendsto (fun n ↦ d n s) atTop (𝓝 (rate Y φ ψ s)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    exact reads_limit h hy hd hr hs
  refine ⟨hk.mono' (aestronglyMeasurable_of_tendsto_ae atTop hm ht) ?_,
    tendsto_integral_of_dominated_convergence _ hm hk hb ht⟩
  filter_upwards [ht,ae_all_iff.mpr hb] with s hs hbound
  exact le_of_tendsto hs.norm (Eventually.of_forall hbound)

end Unified.Mild
#print axioms Unified.Mild.drift_limit
