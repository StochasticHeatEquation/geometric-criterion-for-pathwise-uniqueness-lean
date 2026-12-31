import Unified.BiasedShift.Client

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Theory15.AfterCut
open SHEClosed.Conditional (Scheme)
namespace Unified.BiasedShift
open Unified.Local16 ClockRoot Window05

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {F : Filtration ℝ≥0 mΩ}
  {P : Measure Ω} [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
  {Q : Measure Ω} {α γ D : ℝ} {r s δ : ℝ≥0}
  {X : Paths.Process Ω} {u : Paths.Field Ω} {μ : FiniteMeasure ℝ} {c : Scheme α} {d : Driver P F α}

def resultC (α γ C : ℝ) := 4*C*tailFactor α*commonPref α γ (capConstant α γ)

def failure (X : Paths.Process Ω) (r s δ : ℝ≥0) (α γ D F : ℝ)
    (R : ℝ≥0 → Ω → ℝ → ℝ) : Set Ω :=
  {ω | ∃ v ≤ δ, level α γ F δ (1+(Unified.Tail.clock α r (time r s δ) R ω).toReal) <
    |normalizedInc X r s α γ D v ω|}

theorem biased_shift_event_test_conditional (h : Range α γ) (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hT : time r s δ ≤ 2) (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34)
    (hp : SchemePath d c γ μ X u) (hQ : Q ≪ P)
    {R : ℝ≥0 → Ω → ℝ → ℝ} (hR : Unified.Tail.Pred F R)
    (hRfin : ∀ᵐ ω ∂Q, Unified.Tail.clock α r (time r s δ) R ω ≠ ∞)
    {C : ℝ} (hC : 0 ≤ C) (hTail : CompensatedTail d Q R C)
    {F₀ : ℝ} (hF : 1 ≤ F₀) {G : Set Ω} (hG : MeasurableSet[F r] G) :
    Q (G ∩ failure X r s δ α γ D F₀ R) ≤
      ENNReal.ofReal (resultC α γ C*(δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ))*Q G := by
  let S : ℕ → Set Ω := fun n => G ∩ {ω | 1+(Unified.Tail.clock α r (time r s δ) R ω).toReal < 2*(2:ℝ)^n ∧
      ∃ v ≤ δ, level α γ F₀ δ ((2:ℝ)^n) < |normalizedInc X r s α γ D v ω|}
  have hsub : G ∩ failure X r s δ α γ D F₀ R ⊆ ⋃ n, S n := by
    intro ω hw
    obtain ⟨n,hn,hn'⟩ := dyadic_shell (show 1 ≤ 1+(Unified.Tail.clock α r (time r s δ) R ω).toReal from
      le_add_of_nonneg_right ENNReal.toReal_nonneg)
    obtain ⟨v,hv,hbad⟩ := hw.2
    refine mem_iUnion.mpr ⟨n,hw.1,hn',v,hv,?_⟩
    have hle : level α γ F₀ δ ((2:ℝ)^n) ≤ level α γ F₀ δ (1+(Unified.Tail.clock α r (time r s δ) R ω).toReal) := by
      unfold level
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) hn (K_pos h).le) (by positivity)
    exact hle.trans_lt hbad
  have hfactor : 0 ≤ C*tailFactor α := by unfold tailFactor; have := normC_pos; positivity
  let L := C*tailFactor α*commonTail α γ (capConstant α γ) F₀ δ
  have hbound : ∀ n : ℕ, Q (S n) ≤ ENNReal.ofReal L * (ENNReal.ofReal (3/4:ℝ))^n * Q G := by
    intro n
    have hA : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have hℓ := level_pos (α:=α) (γ:=γ) hF (show 0 < (δ:ℝ) from hδ) hA
    have hBound := fixed_level_event_test h hs hδ hδ' hT hD hD' hp hQ hR hRfin hC hTail
      (l:=level α γ F₀ δ ((2:ℝ)^n)) (A:=2*(2:ℝ)^n) hℓ (by positivity) hG
    have hRate := level_dyadic_bound h (capConstant_pos α γ).le hF (show 0 < (δ:ℝ) from hδ) (show (δ:ℝ) ≤ 1 from hδ') n
    have hcap : capLevel α γ δ (level α γ F₀ δ ((2:ℝ)^n)) = cap α γ (capConstant α γ) F₀ δ ((2:ℝ)^n) := rfl
    refine hBound.trans ?_
    rw [← ENNReal.ofReal_pow (by norm_num : (0:ℝ) ≤ 3/4),
      ← ENNReal.ofReal_mul (mul_nonneg hfactor (commonTail_nonneg (capConstant_pos α γ).le hF (show 0 < (δ:ℝ) from hδ)))]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    unfold tailBudget
    rw [hcap,mul_assoc (C*tailFactor α) (commonTail α γ (capConstant α γ) F₀ δ)]
    exact mul_le_mul_of_nonneg_left hRate hfactor
  refine (measure_mono hsub).trans ((measure_iUnion_le S).trans ?_)
  refine (tsum_le_tsum hbound).trans_eq ?_
  simp_rw [mul_assoc, ← mul_comm (Q G)]
  rw [ENNReal.tsum_mul_left,ENNReal.tsum_mul_left,ENNReal.tsum_geometric]
  have he : (1-ENNReal.ofReal (3/4:ℝ))⁻¹ = 4 := by
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (by norm_num : (0:ℝ) ≤ 3/4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : 0 < (1:ℝ)-3/4)]
    norm_num
  rw [he]
  have hL : 0 ≤ L := mul_nonneg hfactor (commonTail_nonneg (capConstant_pos α γ).le hF (show 0 < (δ:ℝ) from hδ))
  have heq : resultC α γ C*((δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ)) = 4*L := by
    unfold resultC L commonTail
    ring
  rw [heq,ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4)]
  norm_num
  ring

theorem biased_shift_actual_pair_conditional (h : Range α γ) {Y : Paths.Process Ω} {v : Paths.Field Ω}
    {μUpper : FiniteMeasure ℝ}
    (hx : SchemePath d c γ μUpper Y v) (hy : SchemePath d c γ μ X u)
    (ho : ∀ᵐ ω ∂P, ∀ t, (X t ω : Measure ℝ) ≤ (Y t ω : Measure ℝ))
    {m : ℝ} (hm : 0 < m) (he : (μUpper.mass:ℝ)-(μ.mass:ℝ)=m)
    {C : ℝ} (hC : 0 ≤ C)
    (hTail : CompensatedTail d (Bias.law P (ratio Y X m) 2) (relativeScheme c γ Y X v u) C)
    (hs : 0 < s) (hδ : 0 < δ) (hδ' : δ ≤ 1) (hT : time r s δ ≤ 2)
    (hD : 31+(δ:ℝ) ≤ D) (hD' : D ≤ 34)
    {F₀ : ℝ} (hF : 1 ≤ F₀) {G : Set Ω} (hG : MeasurableSet[F r] G) :
    (Bias.law P (ratio Y X m) 2) (G ∩ failure X r s δ α γ D F₀ (relativeScheme c γ Y X v u)) ≤
      ENNReal.ofReal (resultC α γ C*(δ:ℝ)^(cPrime α γ)*F₀^(-cPrime α γ))*
        (Bias.law P (ratio Y X m) 2) G := by
  let Q := Bias.law P (ratio Y X m) 2
  obtain ⟨_,hQ,_⟩ := scheme_biased_mass hx hy ho hm he 2
  have hR := relativeScheme_pred hx hy
  have hfin : ∀ᵐ ω ∂Q, Unified.Tail.clock α r (time r s δ) (relativeScheme c γ Y X v u) ω ≠ ∞ := by
    filter_upwards [relativeScheme_clock_finite h hx hy ho hm he 2] with ω hw
    exact ne_top_of_le_ne_top hw (lintegral_mono_set (Ioc_subset_Ioc r.val_nonneg (NNReal.coe_le_coe.mpr hT)))
  exact biased_shift_event_test_conditional h hs hδ hδ' hT hD hD' hy hQ hR hfin hC hTail hF hG

#print axioms biased_shift_actual_pair_conditional
end Unified.BiasedShift
