import Unified.VisitPair.OrdinaryRead46

/-! The short estimate for the single cut used in the first observation.
The physical compact-loss result is applied only to the increment,
which is supported on the fixed compact interval [-1,1]. -/
open MeasureTheory ProbabilityTheory Set Filter Real SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section

namespace Unified.VisitPair.FirstSampling
open Local16
open Local17.Physical (powerIndex)
open Laplace30 (Regularization SchemeTerminal Terminal Test obs value payoff
  terminal_family_B106 scheme_data all_borel_order value_nn uniform_small
  compact_loss_production cutoff cutoff_pos SmallAt)
open Laplace30.Coarse (modified modified_test modified_obs windowOne windowTest window_test)
open Laplace30.Coarse.FirstVisit (uniform_actual actual_laplace_order)
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right

universe w j
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 160000
variable {α γ H C₂ c C e : ℝ}

/-- The multiplicative part of the actual order extends to the bounded
Borel indicator by the heat mean. -/
theorem actual_product {r : Regularization α} {K : Terminal}
    (ok : RootAux.Admissible α γ) (hs : SchemeTerminal.{w} r γ 1 K)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) :
    Laplace30.Multiplies (value K f) := by
  refine (all_borel_order hs.prob (hs.mean zero_lt_one) ?_ hf).2.1
  intro g B hg cg kg
  refine actual_laplace_order ok r 1 zero_lt_one K hs g B hg ?_ ?_
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [(show IsCompact (tsupport g) from kg).compl_mem_cocompact] with x hx
    exact (image_eq_zero_of_notMem_tsupport (show x ∉ tsupport g from hx)).symm
  · exact finite_empty.subset fun x h => False.elim (h cg.continuousAt)

/-- L11 with its uniform constant, on the original unit window. The
choice of cut and required accuracy may affect the thresholds only. -/
theorem physical_cut (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    ∃ L : ℝ, 0 < L ∧ ∀ c δ : ℝ, 0 < c → 0 < δ →
      Near fun t : Trial.{w} α γ =>
        inc t.P t.X t.Y 1 (cutTest c) ≤ L * total t.ν + δ := by
  have ok : RootAux.Admissible α γ := ⟨ha.1,ha.2,hg.1,hg.2⟩
  obtain ⟨L,hL,loss⟩ := compact_loss_production.{w} ha hg
  refine ⟨L,hL,?_⟩
  intro c δ hc hd
  let f := windowTest unit c
  have hf : Test f (1/c) := window_test unit_meas hc
  let p := fun (_ : Regularization α) (K : Terminal) =>
    ∀ ν : State, supported ν → total ν ≤ 1 →
      1 - value K f ν ≤ L * total ν + δ
  have seq : ∀ (r : ℕ → Regularization α) (P : ℕ → Terminal), Laplace30.Vanishing r →
      (∀ n, SchemeTerminal.{w} (r n) γ 1 (P n)) → ∀ᶠ n in atTop, p (r n) (P n) := by
    intro r P hr hs
    filter_upwards [loss 1 zero_lt_one r P hr hs (Icc (-1:ℝ) 1)
      isCompact_Icc (1/c) δ hd] with n hn
    intro ν hv hz
    have hsize : Laplace30.mass ν ≤ ((1:ℝ≥0):ℝ) ^ (powerIndex α γ + 1/2) := by
      simpa only [NNReal.coe_one,Real.one_rpow] using (show Laplace30.mass ν ≤ 1 from hz)
    have hnul : ν (Icc (-1:ℝ) 1)ᶜ = 0 := by
      apply ENNReal.coe_injective
      rw [FiniteMeasure.ennreal_coeFn_eq_coeFn_toMeasure,ENNReal.coe_zero]
      exact hv
    simpa only [NNReal.coe_one,Real.one_rpow,mul_one,Laplace30.mass,total,mass] using hn ν hnul hsize f hf
  obtain ⟨n,bound⟩ := uniform_small (γ:=γ) (T:=1) p seq
  refine ⟨cutoff n,(n:ℝ)+1,cutoff_pos n,by positivity,?_⟩
  intro t ht
  obtain ⟨K,hs,_⟩ := terminal_family_B106 t.d (ordinaryReg t.b) ok 1
  have small : SmallAt n (ordinaryReg t.b) :=
    ⟨ht.2.1,(Icc_subset_Icc (neg_le_neg (le_add_of_nonneg_right zero_le_one))
      (le_add_of_nonneg_right zero_le_one)).trans ht.2.2⟩
  have hl := bound _ small K hs t.ν t.supp t.size
  have prod := actual_product ok hs hf t.μ t.ν
  have hprob := hs.prob t.μ
  have h0 : 0 ≤ total t.ν := measureReal_nonneg
  rw [cut_reading,(physical_readings ok t hs hf).2]
  calc
    Laplace30.delta K f t.μ t.ν ≤ value K f t.μ * (1 - value K f t.ν) := by
      rw [Laplace30.delta,mul_sub,mul_one]
      exact sub_le_sub_left prod _
    _ ≤ value K f t.μ * (L * total t.ν + δ) :=
      mul_le_mul_of_nonneg_left hl (value_nn _ _ _)
    _ ≤ L * total t.ν + δ := mul_le_of_le_one_left (by positivity) (hf.value_le K t.μ)

/-- Ordinary first assertion of two-visits with physical input. This is
the precise FirstWindow accepted by L51's sampling adapter. -/
theorem first_window_actual (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (hH : 32 ≤ H) (C₂ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C := by
  obtain ⟨A,hA,modified_bound⟩ := physical_modified.{w} ha hg hH C₂
  obtain ⟨L,hL,cut⟩ := physical_cut.{w} ha hg
  obtain ⟨k⟩ := first_constants hA zero_lt_one (heatKernel_nonneg H 0) hL.le
  refine ⟨k.c,k.U,k.low,k.upper,?_⟩
  intro e he
  let δ := e / (exp 1 * k.c)
  have pos := mul_pos (exp_pos 1) k.low
  have hd : 0 < δ := div_pos he pos
  apply (cut k.c δ k.low hd).map
  intro t upper hm
  have eq : exp 1*k.c*δ = e := mul_div_cancel₀ _ pos.ne'
  rw [← eq]
  exact first_obs (pair_of_paths (b:=t.b) t.x t.y) measureReal_nonneg
    (show 0 < H from by linarith) k (modified_bound t hm k.ε ⟨k.pos.le,k.small⟩) upper

end Unified.VisitPair.FirstSampling
