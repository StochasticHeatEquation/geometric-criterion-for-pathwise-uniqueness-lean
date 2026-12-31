import Unified.Local16.ShortTransfer
import Unified.Theory05.BorelWhite
import Unified.MildSemigroup

open MeasureTheory Set Filter Topology SheTheorem Unified Unified.Gaussian
open Unified.Local16.Control Theory05.Walsh
open scoped NNReal ENNReal BoundedContinuousFunction
noncomputable section
namespace Unified.Theory01.WhiteSuccess

variable {D γ K C M q η δ N : ℝ} {n : ℕ} {S : Set ℝ}

theorem norm_sup (A : ℝ →ᵇ ℝ) : ‖A‖ = supA A := by
  rw [BoundedContinuousFunction.norm_eq_iSup_norm]
  simp only [Real.norm_eq_abs, supA, iSup]

/-- Upper energy using only the common support, height and cutoff. -/
def capCost (S : Set ℝ) (γ K N : ℝ) (T : ℝ≥0) : ℝ :=
  ((N ^ (1-γ) / (Real.sqrt 2 * (T:ℝ))) * K)^2 * volume.real S *
    volume.real (Ioc (0:ℝ) T)

theorem cost_bound (hS : IsCompact S) (A : ℝ →ᵇ ℝ) (hs : Function.support A ⊆ S)
    (hk : ‖A‖ ≤ K) (γ N : ℝ) (T : ℝ≥0) : budget A γ N T ≤ capCost S γ K N T := by
  let c := N ^ (1-γ) / (Real.sqrt 2 * (T:ℝ))
  let B := ENNReal.ofReal ((c*K)^2)
  have h : rate A γ N T ≤ B * volume S := by
    calc
      _ ≤ ∫⁻ x, S.indicator (fun _ => B) x ∂volume := by
        apply lintegral_mono
        intro x
        by_cases hx : x ∈ S
        · rw [indicator_of_mem hx]
          change ‖(c*A x)^2‖ₑ ≤ ENNReal.ofReal ((c*K)^2)
          rw [Real.eNorm_eq_ofReal (sq_nonneg (c*A x))]
          refine ENNReal.ofReal_le_ofReal (sq_le_sq.mpr ?_)
          change |c*A x| ≤ |c*K|
          rw [abs_mul,abs_mul]
          apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
          exact (show |A x| ≤ ‖A‖ by simpa using A.norm_coe_le_norm x).trans
            (hk.trans (le_abs_self _))
        · have hz : A x = 0 := Function.notMem_support.mp (mt (@hs x) hx)
          simp [major,hz]
      _ = _ := by rw [lintegral_indicator hS.measurableSet,setLIntegral_const]
  have fin : B * volume S * volume (Ioc (0:ℝ) T) ≠ ∞ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      hS.measure_lt_top.ne) measure_Ioc_lt_top.ne
  refine (ENNReal.toReal_mono fin (mul_le_mul_of_nonneg_right h bot_le)).trans_eq ?_
  rw [ENNReal.toReal_mul,ENNReal.toReal_mul,show B.toReal = (c*K)^2 from
    ENNReal.toReal_ofReal (sq_nonneg _)]
  rfl

/-- Choose the duration range before the height and before any random data. -/
theorem choose_cut (hg : γ < 1) (hq : 1 < q) (he : 0 < η) (C : ℝ) (n : ℕ) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioo 0 δ₀, δ < 1 ∧
      ∃ N : ℝ, 0 < N ∧ testBudget n C ((1-γ)/2) q δ N ≤ η/4 := by
  let e := (1-γ)/2
  have hp : 0 < e := half_pos (sub_pos.mpr hg)
  let f := fun δ : ℝ => (n:ℝ) * (C * (δ + δ^e))
  have hf : Tendsto f (𝓝[>] 0) (𝓝 0) := by
    have cf : Continuous f := continuous_const.mul
      (continuous_const.mul (continuous_id'.add (Real.continuous_rpow_const hp.le)))
    simpa only [f,Real.zero_rpow hp.ne',add_zero,mul_zero] using
      (cf.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  have hv : ∀ᶠ δ in 𝓝[>] (0:ℝ), δ < 1 ∧ f δ < η/4 :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds zero_lt_one)).and
      (hf.eventually (gt_mem_nhds (by positivity)))
  obtain ⟨δ₀,h₀,hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hv
  refine ⟨δ₀,h₀,fun δ hδ => ⟨(hsub hδ).1,?_⟩⟩
  have ht : Tendsto (fun N : ℝ => N^(1-q)) atTop (𝓝 0) := by
    rw [show 1-q = -(q-1) by ring]
    exact tendsto_rpow_neg_atTop (sub_pos.mpr hq)
  have hb : Tendsto (testBudget n C e q δ) atTop (𝓝 (f δ)) := by
    unfold testBudget
    simpa only [f,zero_mul,add_zero] using
      (((ht.mul_const (δ^(-q/2))).const_add (δ+δ^e)).const_mul C).const_mul (n:ℝ)
  obtain ⟨N,hN,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (hb.eventually (gt_mem_nhds (hsub hδ).2))).exists
  exact ⟨N,hN,h.le⟩

end Unified.Theory01.WhiteSuccess
