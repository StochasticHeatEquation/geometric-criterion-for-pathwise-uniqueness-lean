import Unified.Local17.WindowPrice

/-! Single-time input at physical time 1-b, before zooming. No tail
hypothesis at any intermediate time and no exponent gap at k+ρ=1. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped Topology ENNReal NNReal

noncomputable section
namespace Unified.Local17.Physical

universe v

def fixedTail (K : Law) (b C : ℝ) : Prop :=
  ∀ μ : State, (1+Z μ)^16 * (K (1-b).toNNReal μ.val).real
    {ν | moment ν b ≤ Z μ/2} ≤ C

variable {K : Law} {k α b C : ℝ}

theorem fixed_tail_full [∀ t, IsMarkovKernel (K t)]
    (hb : b ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k) (tail : fixedTail K b C) (μ : State) :
    (1+Z μ)^16 * (full K k b μ.val).real (narrowTail (Z μ)) ≤ C := by
  rw [full,Kernel.map_apply _ (focus_meas _ _ _),
    map_measureReal_apply (focus_meas _ _ _) (tail_meas _)]
  refine (mul_le_mul_of_nonneg_left (measureReal_mono ?_) (by have := zn μ; positivity)).trans
    (tail μ)
  intro ν h
  change moment (focus b k 0 ν) 1 ≤ Z μ/2 at h
  rw [focus_narrow hb.1] at h
  have hi : 1 ≤ b^(-k) := by
    simpa using Real.rpow_le_rpow_of_nonpos hb.1 hb.2.le (neg_nonpos.mpr hk)
  exact (le_mul_of_one_le_left (tail_nonneg ν b) hi).trans h

theorem window_of_tail_means [∀ t, IsMarkovKernel (K t)]
    (law : ∀ s ∈ Ioc (0:ℝ) 1, ∀ μ, heatRead K s μ) (narrow : narrowLaw K k)
    (sem : scaleLaw K k) (hb : b ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k)
    (hc : 0 ≤ C) (tail : fixedTail K b C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc b 1, ∀ μ, readQ K focus k s wide μ ≤ L * wide μ := by
  let D := b ^ (-k)
  have hd : 1 ≤ D := by
    simpa [D] using Real.rpow_le_rpow_of_nonpos hb.1 hb.2.le (neg_nonpos.mpr hk)
  have dp := zero_lt_one.trans_le hd
  have ub (t : ℝ) (ht : b ≤ t) : t ^ (-k) ≤ D :=
    Real.rpow_le_rpow_of_nonpos hb.1 ht (neg_nonpos.mpr hk)
  let L := 1 + D * Real.sqrt 128 + (4*D)^16 + 2*C
  refine ⟨L,by unfold L; positivity,fun s hs μ => ?_⟩
  have sp := hb.1.trans_le hs.1
  have ss : s ∈ Ioc (0:ℝ) 1 := ⟨sp,hs.2⟩
  let t := b/s
  have ht : t ∈ Icc b 1 := ⟨(le_div_iff₀ sp).mpr (mul_le_of_le_one_right hb.1.le hs.2),
    (div_le_one sp).mpr hs.1⟩
  have tt : t ∈ Ioc (0:ℝ) 1 := ⟨hb.1.trans_le ht.1,ht.2⟩
  have eq : full K k t ∘ₖ full K k s = full K k b := by
    rw [sem s ss t tt,show s*t = b from mul_div_cancel₀ b sp.ne']
  have mass (u : ℝ) (hu : u ∈ Ioc (0:ℝ) 1) (ν : FM) :
      IsProbabilityMeasure (full K k u ν) :=
    ⟨full_mass k ν (law u hu ν)⟩
  have rd := law s ss μ
  have mv : Measurable V := measurable_weight my mz (1/4) 8
  rw [← full_read (show Measurable wide by rw [← restore_V]; exact restore_meas mv)]
  by_cases e : μ = 0
  · subst μ
    rw [← restore_V,full_restored sp rd mv,restoreZero_zero,restoreZero_zero,mul_zero]
  let x : State := ⟨μ,e⟩
  let _ : IsProbabilityMeasure (full K k s μ) := mass s ss μ
  obtain ⟨iy,ey⟩ := wide_short rd sp k
  refine wide_expectation hd x (wide_integrable sp μ rd k) iy ?_ ?_
  · rw [ey,mul_assoc]
    have m : 1+127*s ∈ Icc (1:ℝ) 128 := ⟨by linarith,by linarith [hs.2]⟩
    exact mul_le_mul (ub s hs.1) (wide_time m μ) (tail_nonneg _ _) dp.le
  · have tr := tail_transfer (mass s ss x.val) (mass t tt)
      (by rw [eq]; exact mass b ⟨hb.1,hb.2.le⟩ x.val) (zp x) dp (fun ν => by
        obtain ⟨iz,ez⟩ := narrow t tt ν
        exact ⟨iz,ez.trans_le (mul_le_mul_of_nonneg_right (ub t ht.1) (tail_nonneg _ _))⟩)
    rw [eq] at tr
    refine (mul_le_mul_of_nonneg_left tr (by have := zn x; positivity)).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (fixed_tail_full hb hk tail x) (by norm_num)

theorem window_of_fixed_tail (starts : ∀ μ, atStart.{v} K α μ)
    (sem : scaleLaw K k) (hb : b ∈ Ioo (0:ℝ) 1) (hk : 0 ≤ k)
    (hc : 0 ≤ C) (tail : fixedTail K b C) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Icc b 1, ∀ μ, readQ K focus k s wide μ ≤ L * wide μ := by
  let _ : ∀ t, IsMarkovKernel (K t) := atStart.markov starts
  exact window_of_tail_means (fun s hs μ => (starts μ).heat s hs)
    (fun _ hs μ => (starts μ).narrow hs k) sem hb hk hc tail

end Unified.Local17.Physical

#check Unified.Local17.Physical.fixedTail
#print axioms Unified.Local17.Physical.fixedTail
#check Unified.Local17.Physical.fixed_tail_full
#print axioms Unified.Local17.Physical.fixed_tail_full
#check Unified.Local17.Physical.window_of_tail_means
#print axioms Unified.Local17.Physical.window_of_tail_means
#check Unified.Local17.Physical.window_of_fixed_tail
#print axioms Unified.Local17.Physical.window_of_fixed_tail
