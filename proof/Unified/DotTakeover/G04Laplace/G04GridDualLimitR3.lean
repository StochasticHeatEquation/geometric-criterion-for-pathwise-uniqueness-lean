import Unified.DotTakeover.G04Laplace.G04GridDualPointR2
open MeasureTheory Set Filter Unified SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace G04.Dual.Grid

variable {Ω : Type*} {E : Type} [mΩ : MeasurableSpace Ω] [mE : MeasurableSpace E]
    {P : Measure Ω} {Q : Measure E} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 mΩ} {G : Filtration ℝ≥0 mE} {X : Paths.Process Ω}
    {V : Paths.Process E} {v : Paths.Field E} {σ : E → WithTop ℝ≥0}
    {R T : ℝ≥0} {B : Set Ω} {α ε h q K : ℝ} {b : Branch} [G.IsRightContinuous]

/-- Actual reflected dual grid sums converge to the fixed positive-lag
symbol integral under the deterministic-time moment bound, discharged
by the original stable/Gaussian smoothed moment theorems. -/
theorem gridDual_fixedLag_read_limit (hX : Adapted F X) (hcX : ∀ᵐ ω ∂P, IsCadlag (fun s => X s ω))
    (hV : Adapted G V) (hcV : ∀ᵐ ζ ∂Q, IsCadlag (fun s => V s ζ))
    (hv : Paths.PredictableField G.predictable v) (hs : IsStoppingTime G σ)
    (hf : ∀ ζ, IsFiniteMeasure (occ α v σ T ζ)) (cap : ℝ≥0∞) (hcap : cap ≠ ∞)
    (hc : ∀ᵐ ζ ∂Q, occ α v σ T ζ univ ≤ cap)
    (hT : 0 < T) (hTR : T < R) (hh : 0 < h) (hh1 : h < 1)
    (he : 0 < ε) (hj : 0 ≤ b.index) (hq : b.index < q) (hq2 : q ≤ 2)
    (hK : 0 ≤ K) (hB : MeasurableSet B)
    (hmom : ∀ t : ℝ≥0, t ∈ Icc (R-T) R → ∀ δ : ℝ, δ ∈ Ioc (0:ℝ) 1 → ∀ x : ℝ,
      (∫⁻ ω, ENNReal.ofReal (HeatStart.evolve (X t ω) δ x)^q ∂P) ≤ ENNReal.ofReal K) :
    Tendsto (fun n => ∫⁻ ζ, ∫⁻ p, gridDualRead P B X V R T b ε h n ζ p ∂occ α v σ T ζ ∂Q) atTop
      (𝓝 (∫⁻ ζ, ∫⁻ p, fixedDualRead P B X V R b ε h ζ p ∂occ α v σ T ζ ∂Q)) := by
  have hM := occFinite_meas hv hs hf
  let f (n : ℕ) (z : E × (ℝ × ℝ)) := gridDualRead P B X V R T b ε h n z.1 z.2
  let g (z : E × (ℝ × ℝ)) := fixedDualRead P B X V R b ε h z.1 z.2
  have hf' (n : ℕ) : Measurable (f n) := gridDualRead_meas hX hV he n
  have hlim : ∀ᵐ ζ ∂Q, ∀ᵐ p ∂occ α v σ T ζ,
      Tendsto (fun n => f n (ζ,p)) atTop (𝓝 (g (ζ,p))) := by
    filter_upwards [hcV] with ζ hz
    filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ,reflected_jump_null hX hcX hTR ζ] with p hp hjump
    have hp' : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hp.1,hp.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
    exact gridDual_point_limit hX hcX hz hT hTR hh hh1 he hj hq hq2 hK hB hmom p hp' hjump
  have hlag : Tendsto (fun n : ℕ => h+(T:ℝ)/(n+1)) atTop (𝓝 h) := by
    have ht := tendsto_const_nhds (x:=h) |>.add
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (T:ℝ))
    simpa only [div_eq_mul_inv,one_mul,mul_zero,add_zero] using ht
  have hbound : ∀ᶠ n in atTop, ∀ᵐ ζ ∂Q, ∀ᵐ p ∂occ α v σ T ζ, f n (ζ,p) ≤ ENNReal.ofReal (1+K) := by
    filter_upwards [hlag.eventually (gt_mem_nhds hh1)] with n hn
    filter_upwards [hcV] with ζ hz
    filter_upwards [occ_ae (α:=α) (v:=v) (σ:=σ) (T:=T) ζ] with p hp
    have hp' : p.1 ∈ Ioc (0:ℝ) (T:ℝ) := ⟨hp.1,hp.2.trans (NNReal.coe_le_coe.mpr (min_le_left _ _))⟩
    let s := p.1.toNNReal
    have hs' : s ∈ Ioc 0 T := ⟨Real.toNNReal_pos.mpr hp'.1,Real.toNNReal_le_iff_le_coe.mpr hp'.2⟩
    have hcoe : (s:ℝ) = p.1 := Real.coe_toNNReal _ hp'.1.le
    have hd1 : h+(meshRight T s n:ℝ)-p.1 ≤ 1 := by
      rw [← hcoe]
      exact (mesh_right_lag_le (h:=h) hT hs' n).trans hn.le
    have hd0 : 0 < h+(meshRight T s n:ℝ)-p.1 := by
      have hright := NNReal.coe_le_coe.mpr (meshIndex_cell hT hs' n).2.2
      change (s:ℝ) ≤ (meshRight T s n:ℝ) at hright
      linarith
    change gridDualRead P B X V R T b ε h n ζ p ≤ ENNReal.ofReal (1+K)
    rw [gridDualRead_physical hz hT hh p hp' n]
    exact physical_symbol_mean_bound he hj hq hq2 hK _ _ ((hX _).mono (F.le _) le_rfl) _ _
      (hmom _ (mesh_forward_time_mem hT hs' n) _ ⟨hd0,hd1⟩ _)
  have ht := finiteKernel_dominated_limit (occFinite α v σ T hf) hM hcap ENNReal.ofReal_ne_top hc hf' hbound hlim
  exact ht

end G04.Dual.Grid
#print axioms G04.Dual.Grid.gridDual_fixedLag_read_limit
