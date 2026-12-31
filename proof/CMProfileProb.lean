import CMProfileLoss

/-! Summable conditional heat-profile bound from single-scale
backward heat moments, on a specified event known at the cut.
It is valid for either law and for arbitrary probability filtrations. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Unified
open scoped NNReal ENNReal
namespace DotCM.Mix
variable {b k x C A q : ℝ} {N : ℕ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s : ℝ≥0} {r K : ℝ}

attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def badHeat (h x k A : ℝ) (Y : Ω → FiniteMeasure ℝ) : Ω → ℝ :=
  (Y ⁻¹' (profile h x k A)ᶜ).indicator (fun _ => (1:ℝ))

def profileBudget (b k C q K r : ℝ) := profileCost b k C ^ q * (1 + K / (1-r))

set_option maxHeartbeats 1800000 in
theorem profile_probability (hb : 0 < b) (hb' : b ≤ 1) (hk : 0 ≤ k)
    (hc : 0 ≤ C) (ha : 0 < A) (hq : 0 < q)
    (hr : 0 ≤ r) (hr' : r < 1) (hK : 0 ≤ K)
    {E : Set Ω} (me : MeasurableSet[F s] E)
    (X Y : Ω → FiniteMeasure ℝ) (my : Measurable Y)
    (start : ∀ᵐ ω ∂P, ω ∈ E → gridStart x k b C N (X ω))
    (hm : ∀ i ≤ N, Integrable (fun ω => lossAt x k b q N i (X ω) (Y ω)) P ∧
      ∀ᵐ ω ∂P, ω ∈ E →
        P[fun z => lossAt x k b q N i (X z) (Y z) | F s] ω ≤ K * r^i) :
    ∀ᵐ ω ∂P, ω ∈ E →
      P[badHeat (b^N) x k A Y | F s] ω ≤ profileBudget b k C q K r / A^q := by
  let f := badHeat (b^N) x k A Y
  let c := profileCost b k C ^ q
  have c0 : 0 ≤ c := by unfold c profileCost scaleCap; positivity
  let d : Ω → ℝ := fun _ => 1
  let J := Finset.range (N+1)
  let g := fun (i : ℕ) (ω : Ω) => lossAt x k b q N i (X ω) (Y ω)
  let G := ∑ i ∈ J, g i
  have mf : Integrable f P := (integrable_const _).indicator
    (my (profile_closed (by positivity : 0 < b^N) x k A).measurableSet.compl)
  have md : Integrable d P := integrable_const _
  have mg (i : ℕ) (hi : i ∈ J) : Integrable (g i) P :=
    (hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).1
  have mG : Integrable G P := integrable_finsetSum' J mg
  have mH : Integrable (A^q • E.indicator f) P :=
    (mf.indicator (F.le s _ me)).const_mul (A^q)
  have mU : Integrable (c • (d + G)) P := (md.add mG).const_mul c
  have maj : A^q • E.indicator f ≤ᵐ[P] c • (d + G) := by
    filter_upwards [start] with ω hω
    have hg : 0 ≤ G ω := by
      unfold G
      rw [Finset.sum_apply]
      exact Finset.sum_nonneg fun i _ => lossAt_nonneg hb _ _ i
    have hn : 0 ≤ c * (1 + G ω) := by positivity
    change A^q * (E.indicator f ω) ≤ c * (1+G ω)
    by_cases he : ω ∈ E
    · rw [indicator_of_mem he]
      change A^q * (Y ⁻¹' (profile (b^N) x k A)ᶜ).indicator d ω ≤ _
      by_cases hf : ω ∈ Y ⁻¹' (profile (b^N) x k A)ᶜ
      · rw [indicator_of_mem hf,show d ω = 1 from rfl,mul_one]
        unfold G
        rw [Finset.sum_apply]
        exact profile_loss hb hb' hk hc ha hq (hω he) hf
      · rwa [indicator_of_notMem hf,mul_zero]
    · rwa [indicator_of_notMem he,mul_zero]
  have bound : ∀ᵐ ω ∂P, ∀ i ∈ J, ω ∈ E → P[g i | F s] ω ≤ K*r^i := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ∈ J
    · filter_upwards [(hm i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).2] with ω h _
      exact h
    · exact ae_of_all _ fun _ h => (hi h).elim
  filter_upwards [condExp_mono (m:=F s) mH mU maj, condExp_smul (μ:=P) (A^q) (E.indicator f) (F s),
    condExp_indicator mf me, condExp_smul (μ:=P) c (d+G) (F s),
    condExp_add md mG (F s),condExp_finsetSum mg (F s),bound] with ω h1 h2 h3 h4 h5 h6 h7 he
  rw [h2,h4,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,h3,indicator_of_mem he,h5,
    Pi.add_apply,h6,Finset.sum_apply,show P[d | F s] = d from condExp_const (F.le s) (1:ℝ)] at h1
  apply (le_div_iff₀' (by positivity : 0 < A^q)).mpr
  exact h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    ((Finset.sum_le_sum (fun i hi => h7 i hi he)).trans (geometric_cost hr hr' hK N))) c0)

end DotCM.Mix
#check @DotCM.Mix.profile_probability
#print axioms DotCM.Mix.profile_probability
