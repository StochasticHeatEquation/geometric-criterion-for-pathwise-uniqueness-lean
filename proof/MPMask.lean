import MPKeep
import MPLoss
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology AnyRank.Stability
namespace AnyRank.MP
open OrderChain.Rank (H)
open Refinement Coordinate
set_option maxHeartbeats 500000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Profile} {s t a b u : ℝ≥0} {i j : Fin R.width}


variable {T : ℝ≥0} {σ : Ω → ℝ≥0}
lemma sweep : ∃ L : ℕ → Finset ℚ, ∀ j, ∀ᶠ n in atTop, j ∈ L n := by
  obtain ⟨f,hf⟩ := exists_surjective_nat ℚ
  refine ⟨fun n => (Finset.range n).image f,?_⟩
  intro j
  obtain ⟨k,rfl⟩ := hf j
  filter_upwards [eventually_gt_atTop k] with n hn
  exact Finset.mem_image.mpr ⟨k,Finset.mem_range.mpr hn,rfl⟩

lemma exhaust {L : ℕ → Finset ℚ} (h : ∀ j, ∀ᶠ n in atTop, j ∈ L n)
    {r : ℝ} {ω : Ω} (h₁ : (σ ω : ℝ) < r) (h₂ : σ ω < T) :
    ∀ᶠ n in atTop, ¬ Live (L n) T σ r ω := by
  obtain ⟨j,hl,hu⟩ := exists_rat_btwn (lt_min h₁ (NNReal.coe_lt_coe.mpr h₂))
  have hp := (σ ω).coe_nonneg.trans hl.le
  have hq : ((j:ℝ).toNNReal:ℝ) = j := Real.coe_toNNReal _ hp
  filter_upwards [h j] with n hn hi
  have e := hi j hn (NNReal.coe_lt_coe.mp (hq.trans_lt (lt_min_iff.mp hu).2))
    (hq.trans_lt (lt_min_iff.mp hu).1)
  exact not_lt_of_ge hl.le (hq ▸ NNReal.coe_lt_coe.mpr e)

lemma mask_loss {L : ℕ → Finset ℚ} (h : ∀ j, ∀ᶠ n in atTop, j ∈ L n)
    (x y : ℕ → Time P) (z : Time P)
    (e : ∀ n, ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, x n r ω = {ω | Live (L n) T σ r ω}.indicator (y n r) ω)
    (zero : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, r ≤ (σ ω:ℝ) ∨ T ≤ σ ω → z r ω = 0) :
    Tendsto (fun n => loss (x n) (y n-z)) atTop (𝓝 0) := by
  have hb : ∀ᵐ r ∂volume, ∀ᵐ ω ∂P, ∀ n, ‖x n r ω‖ ≤ ‖y n r ω‖ := by
    filter_upwards [ae_all_iff.mpr e] with r hr
    filter_upwards [ae_all_iff.mpr hr] with ω hw n
    rw [hw n]
    exact norm_indicator_le_norm_self _ _
  apply lift_loss
  · filter_upwards [hb] with r hr n
    exact Lp.norm_le_norm_of_ae_le (hr.mono fun ω hw => hw n)
  filter_upwards [hb,zero,ae_all_iff.mpr e] with r hr hz he
  apply lift_loss (fun n => x n r) (fun n => y n r) (z r) hr
  filter_upwards [hr,hz,ae_all_iff.mpr he] with ω hw hw' he'
  apply tendsto_const_nhds.congr'
  by_cases k : r ≤ (σ ω:ℝ) ∨ T ≤ σ ω
  · filter_upwards with n
    rw [hw' k,sub_zero,loss,max_eq_right]
    nlinarith [hw n,norm_nonneg (x n r ω)]
  push Not at k
  filter_upwards [exhaust h k.1 k.2] with n hn
  rw [he' n,indicator_of_notMem hn,loss,norm_zero,max_eq_right]
  nlinarith
#print axioms mask_loss
