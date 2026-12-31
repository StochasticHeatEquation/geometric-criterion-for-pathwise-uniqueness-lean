import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! Conditional entropy recurrence. Use deterministic rational tilts first.
No lower bound on the likelihood or integrability of its logarithm is needed. -/
open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified.G20Exact.Entropy

theorem tangent {y : ℝ} (hy : 0 ≤ y) (t : ℝ) :
    (t+1)*y - y*Real.log y ≤ Real.exp t := by
  rcases hy.eq_or_lt with e|h
  · subst y
    simpa using (Real.exp_pos t).le
  have q := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (t - Real.log y)) h.le
  rw [Real.exp_sub,Real.exp_log h,div_mul_cancel₀ _ h.ne'] at q
  linarith

theorem linear_test {δ U y a : ℝ} (hδ : 0 < δ) (h1 : δ ≤ 1) (hU : 0 < U)
    (hy : 0 ≤ y) (ha : 0 ≤ a ∧ a ≤ U) (c : ℝ) :
    (δ/U * (y*a) - y*Real.log y) + (c+1)*y ≤
      Real.exp c + (Real.exp c * ((1+δ)*(δ/U))) * a := by
  let t := δ/U * a
  have hp : 0 ≤ t := mul_nonneg (div_pos hδ hU).le ha.1
  have ht : t ≤ δ := (mul_le_mul_of_nonneg_left ha.2 (div_pos hδ hU).le).trans_eq
    (div_mul_cancel₀ _ hU.ne')
  have bd : Real.exp t ≤ 1 + (1+δ)*t := by
    have z := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le
      (show |t| ≤ 1 by rw [abs_of_nonneg hp]; exact ht.trans h1))
    nlinarith [mul_le_mul_of_nonneg_right ht hp]
  have q := tangent hy (c+t)
  rw [Real.exp_add] at q
  have w := q.trans (mul_le_mul_of_nonneg_left bd (Real.exp_pos c).le)
  unfold t at w
  linarith

/-- Optimize a countable family of inequalities pointwise, including X = 0. -/
theorem optimize {z x a d : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (h : ∀ q : ℚ, z + ((q : ℝ)+1)*x ≤ Real.exp q + (Real.exp q*d)*a) :
    z ≤ d*(x*a) - x*Real.log x := by
  have allc (c : ℝ) : z + (c+1)*x ≤ Real.exp c + (Real.exp c*d)*a := by
    refine Rat.denseRange_cast.induction_on c ?_ h
    exact isClosed_le (by fun_prop) (by fun_prop)
  rcases hx.eq_or_lt with e|p
  · subst x
    simp only [zero_mul,mul_zero,sub_zero]
    by_contra! hpos
    have den : 0 < 2*(1+d*a) := by positivity
    have l := allc (Real.log (z / (2*(1+d*a))))
    rw [Real.exp_log (div_pos hpos den),mul_zero,add_zero] at l
    linarith [div_mul_cancel₀ z den.ne']
  · have l := allc (Real.log x)
    rw [Real.exp_log p] at l
    linarith

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {A X Y : Ω → ℝ} {U δ : ℝ}

theorem cond_linear {S : MeasurableSpace Ω} (hm : S ≤ m) (f g : Ω → ℝ) (hf : Integrable f P)
    (hg : Integrable g P) (a b c : ℝ)
    (h : ∀ᵐ ω ∂P, f ω + a * g ω ≤ b + c * A ω) (hi : Integrable A P) :
    ∀ᵐ ω ∂P, (P[f | S]) ω + a * (P[g | S]) ω ≤ b + c * (P[A | S]) ω := by
  have ia : Integrable (a • g) P := hg.const_mul a
  have ic : Integrable (c • A) P := hi.const_mul c
  have ib : Integrable (fun _ : Ω => b) P := integrable_const _
  have q := condExp_mono (m := S) (hf.add ia) (ib.add ic) h
  filter_upwards [q,condExp_add hf ia S,condExp_add ib ic S,
    condExp_smul (μ := P) a g S,condExp_smul (μ := P) c A S] with ω hw l r l' r'
  rw [l,r,Pi.add_apply,Pi.add_apply,l',r',condExp_const hm] at hw
  exact hw

theorem conditional_step {S : MeasurableSpace Ω} (hm : S ≤ m) (hy : 0 ≤ᵐ[P] Y) (iy : Integrable Y P)
    (ey : Integrable (fun ω => Y ω * Real.log (Y ω)) P)
    (hx : P[Y | S] =ᵐ[P] X)
    (ma : StronglyMeasurable[m] A) (ha : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ U)
    (hu : 0 < U) (hd : 0 < δ) (h1 : δ ≤ 1) :
    ∀ᵐ ω ∂P,
      (P[(fun w => δ/U * (Y w * A w) - Y w * Real.log (Y w)) | S]) ω ≤
        ((1+δ)*(δ/U)) * (X ω * (P[A | S]) ω) - X ω * Real.log (X ω) := by
  let f := fun w => δ/U * (Y w * A w) - Y w * Real.log (Y w)
  have norm : ∀ᵐ ω ∂P, ‖A ω‖ ≤ U := ha.mono fun ω hw => by
    rw [Real.norm_eq_abs,abs_of_nonneg hw.1]
    exact hw.2
  have ia : Integrable A P := (integrable_const U).mono' ma.aestronglyMeasurable norm
  have fi : Integrable f P :=
    ((iy.mul_bdd ma.aestronglyMeasurable norm).const_mul (δ/U)).sub ey
  have q (c : ℚ) : ∀ᵐ ω ∂P,
      (P[f | S]) ω + ((c:ℝ)+1) * (P[Y | S]) ω ≤
        Real.exp c + (Real.exp c * ((1+δ)*(δ/U))) * (P[A | S]) ω := by
    refine cond_linear (m := m) hm f Y fi iy _ _ _ ?_ ia
    filter_upwards [hy,ha] with w hw hw'
    exact linear_test hd h1 hu hw hw' c
  have na : 0 ≤ᵐ[P] A := ha.mono fun _ h => h.1
  filter_upwards [ae_all_iff.mpr q, hx, condExp_nonneg (m := S) hy,
    condExp_nonneg (m := S) na] with ω hw he hx' ha'
  rw [← he]
  exact optimize (x := (P[Y | S]) ω) (a := (P[A | S]) ω)
    (d := (1+δ)*(δ/U)) (z := (P[f | S]) ω) hx' ha' (by positivity) hw

def H (P : Measure Ω) (D : Ω → ℝ) := ∫ ω, D ω * Real.log (D ω) ∂P

def tilted (P : Measure Ω) (D : Ω → ℝ) : Measure Ω :=
  P.withDensity (fun ω => ENNReal.ofReal (D ω))

abbrev Time := Set.Icc (0 : ℝ) 2
def terminal : Time := ⟨2,by norm_num,le_rfl⟩

variable {F : Filtration Time m} {D : Time → Ω → ℝ} {s t : Time}

theorem read_at (mart : Martingale D F P) (nn : 0 ≤ᵐ[P] D terminal)
    (ht : t ≤ terminal) (ma : StronglyMeasurable[F t] A)
    (bd : ∀ᵐ ω ∂P, ‖A ω‖ ≤ U) :
    (∫ ω, A ω ∂tilted P (D terminal)) = ∫ ω, D t ω * A ω ∂P := by
  have hD := mart.integrable terminal
  have hA : AEStronglyMeasurable A P := (ma.mono (F.le t)).aestronglyMeasurable
  have hi : Integrable (D terminal * A) P := hD.mul_bdd hA bd
  have hq : (∫ ω, A ω ∂tilted P (D terminal)) = ∫ ω, (D terminal * A) ω ∂P := by
    rw [tilted,integral_withDensity_eq_integral_toReal_smul₀
      hD.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards [nn] with ω hω
    simp only [ENNReal.toReal_ofReal (show 0 ≤ D terminal ω from hω),smul_eq_mul,Pi.mul_apply]
  rw [hq,← integral_condExp (F.le t) (f := D terminal * A)]
  apply integral_congr_ae
  filter_upwards [condExp_mul_of_stronglyMeasurable_right ma hi hD,
    mart.condExp_ae_eq ht] with ω hw he
  rw [hw,Pi.mul_apply,he]

/-- C = 1. Only nonnegativity at t and 2 and finite entropy at s,t are used.
Mean one ensures the tilted measure has mass one but is not needed for the bound. -/
theorem conditional_entropy_recurrence
    (mart : Martingale D F P) (st : s < t) (ht : t ≤ terminal)
    (nn : 0 ≤ᵐ[P] D terminal) (nt : 0 ≤ᵐ[P] D t)
    (es : Integrable (fun ω => D s ω * Real.log (D s ω)) P)
    (et : Integrable (fun ω => D t ω * Real.log (D t ω)) P)
    (ma : Measurable[F t] A) (ha : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ U)
    (hu : 0 < U) (hd : 0 < δ) (h1 : δ ≤ 1) :
    (∫ ω, A ω ∂tilted P (D terminal)) ≤
      (1+δ) * (∫ ω, (P[A | F s]) ω ∂tilted P (D terminal)) +
        U/δ * (H P (D t) - H P (D s)) := by
  let B := P[A | F s]
  have mt := ma.stronglyMeasurable
  have ms : StronglyMeasurable[F s] B := stronglyMeasurable_condExp
  have at' := mt.mono (F.le t)
  have nb : ∀ᵐ ω ∂P, ‖A ω‖ ≤ U := ha.mono fun ω h => by
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2
  have ia : Integrable A P := (integrable_const U).mono' at'.aestronglyMeasurable nb
  have na : 0 ≤ᵐ[P] A := ha.mono fun _ h => h.1
  have ba : A ≤ᵐ[P] (fun _ => U) := ha.mono fun _ h => h.2
  have q := condExp_mono (m := F s) ia (integrable_const U) ba
  rw [condExp_const (F.le s)] at q
  have sb : ∀ᵐ ω ∂P, ‖B ω‖ ≤ U := by
    filter_upwards [q,condExp_nonneg (m := F s) na] with ω hx hy
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ B ω from hy)]
    exact hx
  have iat := (mart.integrable t).mul_bdd at'.aestronglyMeasurable nb
  have ibs := (mart.integrable s).mul_bdd (ms.mono (F.le s)).aestronglyMeasurable sb
  have step := conditional_step (F.le s) nt (mart.integrable t) et
    (mart.condExp_ae_eq st.le) at' ha hu hd h1
  have bound :
      (∫ ω, (P[(fun w => δ/U * (D t w * A w) - D t w * Real.log (D t w)) | F s]) ω ∂P)
      ≤ ∫ ω, ((1+δ)*(δ/U)) * (D s ω * B ω) - D s ω * Real.log (D s ω) ∂P :=
    integral_mono_ae integrable_condExp ((ibs.const_mul _).sub es) step
  rw [integral_condExp (F.le s), integral_sub (iat.const_mul (δ/U)) et,
    integral_sub (ibs.const_mul ((1+δ)*(δ/U))) es, integral_const_mul,
    integral_const_mul] at bound
  rw [read_at mart nn ht mt nb, read_at mart nn (st.le.trans ht) ms sb]
  unfold H
  apply le_of_mul_le_mul_left _ (div_pos hd hu)
  rw [mul_add, ← mul_assoc (δ/U) (U/δ), div_mul_div_cancel₀ hu.ne',
    div_self hd.ne',one_mul]
  change δ/U * (∫ ω, D t ω * A ω ∂P) ≤
    δ/U * ((1+δ) * ∫ ω, D s ω * B ω ∂P) + _
  linarith


/-- The original interval, a named terminal law, and any P-version of A_s. -/
theorem original {Q : Measure[m] Ω} {B : Ω → ℝ}
    (mart : Martingale D F P)
    (nn : ∀ r, 0 ≤ᵐ[P] D r) (mean : ∀ r, (∫ ω, D r ω ∂P) = 1)
    (law : Q = P.withDensity (fun ω => ENNReal.ofReal (D terminal ω)))
    (entropy : ∀ r, Integrable (fun ω => D r ω * Real.log (D r ω)) P)
    (st : s < t) (ma : Measurable[F t] A)
    (ha : ∀ᵐ ω ∂P, 0 ≤ A ω ∧ A ω ≤ U)
    (version : B =ᵐ[P] P[A | F s])
    (hu : 0 < U) (hd : 0 < δ) (h1 : δ ≤ 1) :
    IsProbabilityMeasure Q ∧
      (∫ ω, A ω ∂Q) ≤ (1 + δ) * (∫ ω, B ω ∂Q) +
        U / δ * (H P (D t) - H P (D s)) := by
  have ac : Q ≪ P := by
    rw [law]
    exact withDensity_absolutelyContinuous _ _
  constructor
  · refine ⟨?_⟩
    rw [law, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal (mart.integrable terminal) (nn terminal),
      mean terminal, ENNReal.ofReal_one]
  · rw [integral_congr_ae (ac.ae_eq version), law]
    exact conditional_entropy_recurrence mart st (show t ≤ terminal from t.property.2)
      (nn terminal) (nn t) (entropy s) (entropy t) ma ha hu hd h1

end SHEUnified.G20Exact.Entropy
end

#check SHEUnified.G20Exact.Entropy.tangent
#print axioms SHEUnified.G20Exact.Entropy.tangent
#check SHEUnified.G20Exact.Entropy.linear_test
#print axioms SHEUnified.G20Exact.Entropy.linear_test
#check SHEUnified.G20Exact.Entropy.optimize
#print axioms SHEUnified.G20Exact.Entropy.optimize
#check SHEUnified.G20Exact.Entropy.cond_linear
#print axioms SHEUnified.G20Exact.Entropy.cond_linear
#check SHEUnified.G20Exact.Entropy.conditional_step
#print axioms SHEUnified.G20Exact.Entropy.conditional_step
#check SHEUnified.G20Exact.Entropy.read_at
#print axioms SHEUnified.G20Exact.Entropy.read_at
#check SHEUnified.G20Exact.Entropy.conditional_entropy_recurrence
#print axioms SHEUnified.G20Exact.Entropy.conditional_entropy_recurrence

#check SHEUnified.G20Exact.Entropy.original
#print axioms SHEUnified.G20Exact.Entropy.original
