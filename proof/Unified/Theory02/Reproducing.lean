import Unified.Theory02.Certificate

noncomputable section
open MeasureTheory Real
open scoped InnerProductSpace
namespace Unified.Theory02

theorem diff_g (x : ℝ) : HasDerivAt (test 0) (-test 1 x) x := by
  have h := ((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp
  convert h using 1
  · funext y
    simp [test]
  · norm_num [test]
    ring

theorem diff_t (x : ℝ) :
    HasDerivAt (test 2) (2 * test 1 x - test 3 x) x := by
  have h := ((hasDerivAt_id' x).pow 2).mul (diff_g x)
  convert h using 1
  · funext y
    simp [test]
  · simp [test]
    ring

/-- An interface for the exponential kernel reproducing lemma.
The lift only needs classical tests whose value and derivative belong to L². -/
structure Reproducing (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (l : ℝ) (K : ℝ → E) where
  positive : 0 < l
  value : E → Lsq
  slope : E → Lsq
  formula : ∀ x y, ⟪x,y⟫_ℝ =
    (⟪slope x,slope y⟫_ℝ + l^2*⟪value x,value y⟫_ℝ)/(2*l)
  eval : E → ℝ → ℝ
  translate : ∀ x y, eval (K x) y = exp (-l * |x-y|)
  reproduce : ∀ h x, ⟪h,K x⟫_ℝ = eval h x
  lift : ∀ (u v : ℝ → ℝ) (U V : Lsq), (∀ x, HasDerivAt u (v x) x) →
    (⇑U =ᵐ[volume] u) → (⇑V =ᵐ[volume] v) →
    ∃ h, value h = U ∧ slope h = V ∧ eval h = u

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {l : ℝ} {K : ℝ → E}

theorem Reproducing.tests (r : Reproducing E l K) : Nonempty (SobolevTests E l K) := by
  have hb (j : ℕ) : ⇑(basis j) =ᵐ[volume] test j := (test_mem j).coeFn_toLp
  have hd : ⇑(-basis 1) =ᵐ[volume] (fun x => -test 1 x) := by
    filter_upwards [Lp.coeFn_neg (basis 1), hb 1] with x hx hx'
    rw [hx, Pi.neg_apply, hx']
  have ht : ⇑((2:ℝ) • basis 1 - basis 3) =ᵐ[volume]
      (fun x => 2 * test 1 x - test 3 x) := by
    filter_upwards [Lp.coeFn_sub ((2:ℝ) • basis 1) (basis 3),
      Lp.coeFn_smul (2:ℝ) (basis 1), hb 1, hb 3] with x hx hs h1 h3
    rw [hx, Pi.sub_apply, hs, Pi.smul_apply, smul_eq_mul, h1, h3]
  obtain ⟨p, hp, dp, ep⟩ := r.lift _ _ _ _ diff_g (hb 0) hd
  obtain ⟨q, hq, dq, eq⟩ := r.lift _ _ _ _ diff_t (hb 2) ht
  refine ⟨⟨p,q,r.value,r.slope,r.formula,hp,hq,dp,dq,?_,?_⟩⟩
  · intro x
    rw [r.reproduce, ep]
  · intro x
    rw [r.reproduce, eq]

theorem support_from_reproducing [CompleteSpace E] {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {n : ℝ → ℝ} (hn : MemLp n 2 (volume : Measure ℝ))
    (hn0 : ∀ᵐ x ∂(volume : Measure ℝ), 0 ≤ n x)
    (hμ : μ = volume.withDensity (fun x => ENNReal.ofReal (n x)))
    (space : Reproducing E l K)
    {Y : Row} (hy : ∀ i, 0 ≤ Y i) (h0 : Y 0 = 1)
    (hD : Y 5 = ∫ x, n x ^ 2) (hC : Y 6 = energy l μ)
    (hG : Y 9 = ∫ x, test 0 x ∂μ) (hT : Y 11 = ∫ x, test 2 x ∂μ)
    (a b : ℝ) {r : Packed} (hs : r.scaled)
    (hen : (∀ i, r.lower i ≤ gramRow 5 mass a b i) ∨
           (∀ i, r.lower i ≤ gramRow 6 (kernel l) a b i)) :
    evalRow r.coeff Y ≤ 0 := by
  obtain ⟨s⟩ := space.tests
  exact gram_support hn hn0 hμ
    (fun x y => (space.reproduce (K x) y).trans (space.translate x y))
    s hy h0 hD hC hG hT a b hs hen

#print axioms Reproducing.tests
#print axioms support_from_reproducing
end Unified.Theory02
