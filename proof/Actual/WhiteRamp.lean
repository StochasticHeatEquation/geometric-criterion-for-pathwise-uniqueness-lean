import Bare.Multiplier
open MeasureTheory Set SheTheorem Unified Unified.Mild Unified.Gaussian SHEClosed.Joint SHEClosed.Conditional SHEClosed.Weighted Filter
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEClosed.Actual
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {v : Paths.Field Ω} {γ : ℝ} {W : WhiteNoise P F}

theorem part_scaled (h : Multiplier W γ v) (f : ℝ →ᵇ ℝ) {s t : ℝ≥0} (hs : s ≤ t)
    (d : ℝ) (k : ℕ) (T : ℝ≥0) :
    h.part (block_good s t d f) k T = d •
      (h.part (flat_good f) k (min T t) - h.part (flat_good f) k (min T s)) := by
  unfold Multiplier.part
  rw [integralUpTo_sub _ _ _ (min_le_min_left T hs)]
  unfold integralUpTo predictableIntegral
  rw [← map_smul]
  apply congrArg (closureIntegral W)
  apply Subtype.ext
  change (timeWindow_memLp (h.stopMem (block_good s t d f) k) 0 T).toLp _ =
    d • (timeWindow_memLp (h.stopMem (flat_good f) k) (min T s) (min T t)).toLp _
  rw [← MemLp.toLp_const_smul]
  apply MemLp.toLp_congr
  filter_upwards with p
  simp only [Pi.smul_apply,smul_eq_mul,zeroExtendField,timeWindow,stopField,integrand,block,indicator,mem_Ioc]
  have : 0 ≤ s := bot_le
  split_ifs <;> (try simp only [mul_assoc,zero_mul,mul_zero]) <;> grind

theorem white_blocks (h : Multiplier W γ v) (f : ℝ →ᵇ ℝ) (T : ℝ≥0) :
    ScalarBlocks P (h.noise T) f (fun ω t => h.noise (min T t) (fun z => f z.2) ω) := by
  refine ⟨fun hg hk => h.noise_add hg hk T,fun hm hb hg hl => h.noise_limit hm hb hg hl T,?_⟩
  intro s t hs d
  let A := fun k => h.part (flat_good f) k (min T t)
  let B := fun k => h.part (flat_good f) k (min T s)
  filter_upwards [h.stopCover, ae_all_iff.mpr fun k => h.noise_part (block_good s t d f) k T,
    ae_all_iff.mpr fun k => h.noise_part (flat_good f) k (min T t),
    ae_all_iff.mpr fun k => h.noise_part (flat_good f) k (min T s),
    ae_all_iff.mpr fun k => Lp.coeFn_sub (A k) (B k),
    ae_all_iff.mpr fun k => Lp.coeFn_smul d (A k - B k)] with ω hw h1 h2 h3 h4 h5
  obtain ⟨k,hk⟩ := (hw.eventually (lt_mem_nhds (WithTop.coe_lt_top T))).exists
  have hkt := (WithTop.coe_le_coe.mpr (min_le_left T t)).trans hk.le
  have hks := (WithTop.coe_le_coe.mpr (min_le_left T s)).trans hk.le
  dsimp only [A,B] at h4 h5
  rw [h1 k hk.le,h2 k hkt,h3 k hks,part_scaled h f hs d k T,h5 k,Pi.smul_apply,
    smul_eq_mul,h4 k,Pi.sub_apply]
  ring

theorem white_ramps (h : Multiplier W γ v) (f : ℝ →ᵇ ℝ) :
    TimeIBP P (fun ω t => h.noise t.toNNReal (fun z => f z.2) ω) (rampAt h.noise f) := by
  apply horizon_ibp h.noise (fun s => h.noise s (fun z => f z.2)) f
  · exact ae_of_all _ fun ω => (h.noise_continuous (flat_good f) ω).isCadlag
  · exact ae_of_all _ fun ω => congrFun (h.noise_initial (flat_good f)) ω
  · exact white_blocks h f

end SHEClosed.Actual
