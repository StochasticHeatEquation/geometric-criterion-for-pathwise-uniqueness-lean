import L13Driver
import Mathlib.Probability.Distributions.Gaussian.Real

/- A Brownian motion relative to F is specified by the conditional
   Gaussian law of each real linear projection of every increment.
   For A in the past, the image of P restricted to A is exactly the
   Gaussian law times P(A), including events of zero probability. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
namespace AnyRank
set_option maxHeartbeats 750000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {n : ℕ} {X : Fin n → ℝ≥0 → Ω → ℝ} {s t : ℝ≥0} {A : Set Ω}

structure Brownian (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Fin n → ℝ≥0 → Ω → ℝ) : Prop where
  zero : ∀ᵐ ω ∂P, ∀ i, X i 0 ω = 0
  cont : ∀ᵐ ω ∂P, ∀ i, Continuous (fun t => X i t ω)
  adapted : ∀ i, StronglyAdapted F (X i)
  law : ∀ s t (A : Set Ω), s ≤ t → MeasurableSet[F s] A → ∀ a : Fin n → ℝ,
    (P.restrict A).map (fun ω => ∑ i, a i * (X i t ω - X i s ω)) =
      P A • gaussianReal 0 ((t - s) * (∑ i, a i ^ 2).toNNReal)

def jump (X : Fin n → ℝ≥0 → Ω → ℝ) (s t : ℝ≥0) (i : Fin n) (ω : Ω) :=
  X i t ω - X i s ω

lemma Brownian.meas (B : Brownian P F X) (s t : ℝ≥0) (i : Fin n) :
    Measurable (jump X s t i) :=
  (((B.adapted i) t).measurable.mono (F.le t) le_rfl).sub
    (((B.adapted i) s).measurable.mono (F.le s) le_rfl)

lemma Brownian.one (B : Brownian P F X) (i : Fin n) (h : s ≤ t) (ha : MeasurableSet[F s] A) :
    (P.restrict A).map (jump X s t i) = P A • gaussianReal 0 (t-s) := by
  unfold jump
  simpa [ite_mul,ite_pow, zero_pow, Finset.sum_ite_eq,Finset.sum_ite_eq'] using
    B.law s t A h ha (fun k => if k = i then 1 else 0)

lemma Brownian.two (B : Brownian P F X) (i j : Fin n) (hne : i ≠ j)
    (h : s ≤ t) (ha : MeasurableSet[F s] A) :
    (P.restrict A).map (jump X s t i + jump X s t j) =
      P A • gaussianReal 0 ((t-s)*2) := by
  let a := fun k : Fin n => if k = i then (1:ℝ) else 0
  let b := fun k : Fin n => if k = j then (1:ℝ) else 0
  have hab (k : Fin n) : (a k + b k)^2 = a k + b k := by
    by_cases hi : k = i
    · subst k
      simp [a,b,hne]
    by_cases hj : k = j <;> simp [a,b,hi,hj,hne.symm]
  have hsum : (∑ k, (a k + b k)^2) = 2 := by
    simp only [hab,Finset.sum_add_distrib]
    simp [a,b,one_add_one_eq_two]
  have he : (fun ω => ∑ k, (a k+b k) * (X k t ω - X k s ω)) =
      jump X s t i + jump X s t j := by
    funext ω
    simp [add_mul,Finset.sum_add_distrib,a,b,ite_mul,jump]
  have hy := B.law s t A h ha (fun k => a k + b k)
  rw [he,hsum] at hy
  simpa using hy

lemma gauss_sq {Y : Ω → ℝ} {v : ℝ≥0} (hm : Measurable Y)
    (h : (P.restrict A).map Y = P A • gaussianReal 0 v) :
    (∫ ω in A, Y ω ^ 2 ∂P) = P.real A * (v:ℝ) := by
  have he : (∫ x, x ^ 2 ∂gaussianReal 0 v) = (v:ℝ) := by
    have hz := variance_eq_integral (μ:=gaussianReal 0 v) (X:=fun x => x)
      measurable_id.aemeasurable
    rw [variance_fun_id_gaussianReal,integral_id_gaussianReal] at hz
    simpa using hz.symm
  rw [← integral_map (μ:=P.restrict A) (f:=fun x : ℝ => x^2)
    hm.aemeasurable (measurable_id.pow_const 2).aestronglyMeasurable,
    h,integral_smul_measure,he,smul_eq_mul]
  rfl

lemma Brownian.mean (B : Brownian P F X) (i : Fin n)
    (h : s ≤ t) (ha : MeasurableSet[F s] A) :
    ∫ ω in A, jump X s t i ω ∂P = 0 := by
  have hmap := integral_map (μ:=P.restrict A) (f:=fun x : ℝ => x)
    (B.meas s t i).aemeasurable measurable_id.aestronglyMeasurable
  rw [B.one i h ha,integral_smul_measure,integral_id_gaussianReal,smul_zero] at hmap
  exact hmap.symm

variable [IsProbabilityMeasure P]
lemma Brownian.mem (B : Brownian P F X) (i : Fin n) (h : s ≤ t) :
    MemLp (jump X s t i) 2 P := by
  have hl := B.one i h (A:=univ) MeasurableSet.univ
  rw [Measure.restrict_univ,measure_univ,one_smul] at hl
  apply (memLp_map_measure_iff (g:=id) measurable_id.aestronglyMeasurable
    (B.meas s t i).aemeasurable).mp
  rw [hl]
  exact memLp_id_gaussianReal' _ (by simp)

lemma Brownian.cov (B : Brownian P F X) (i j : Fin n)
    (h : s ≤ t) (ha : MeasurableSet[F s] A) :
    (∫ ω in A, jump X s t i ω * jump X s t j ω ∂P) =
      ((t:ℝ)-s) * (P.real A * (if i = j then (1:ℝ) else 0)) := by
  have hi := gauss_sq (B.meas s t i) (B.one i h ha)
  rw [NNReal.coe_sub h] at hi
  by_cases he : i = j
  · subst j
    simpa [sq,mul_comm] using hi
  have hj := gauss_sq (B.meas s t j) (B.one j h ha)
  have hs := gauss_sq ((B.meas s t i).add (B.meas s t j)) (B.two i j he h ha)
  rw [NNReal.coe_sub h] at hj
  rw [NNReal.coe_mul,NNReal.coe_sub h,NNReal.coe_ofNat] at hs
  have hi' := (B.mem i h).integrable_sq.integrableOn (s:=A)
  have hj' := (B.mem j h).integrable_sq.integrableOn (s:=A)
  have hm := ((B.mem i h).integrable_mul (B.mem j h)).integrableOn (s:=A)
  have heq (ω : Ω) : ((jump X s t i + jump X s t j) ω)^2 =
      (jump X s t i ω)^2 + (jump X s t j ω)^2 +
      2 * (jump X s t i ω * jump X s t j ω) := by
    rw [Pi.add_apply]
    ring
  simp only [heq] at hs
  have h1 : Integrable (fun ω => (jump X s t i ω)^2 + (jump X s t j ω)^2) (P.restrict A) :=
    hi'.add hj'
  have h2 : Integrable (fun ω => 2 * (jump X s t i ω * jump X s t j ω)) (P.restrict A) :=
    hm.const_mul 2
  rw [integral_add h1 h2,integral_add hi' hj',
    integral_const_mul,hi,hj] at hs
  rw [if_neg he]
  linarith

def Brownian.driver (R : Profile) {Y : Fin R.width → ℝ≥0 → Ω → ℝ}
    (B : Brownian P F Y) : Driver P F R where
  path := Y
  continuous := B.cont
  adapted := B.adapted
  mem i _ _ h := B.mem i h
  centered i _ _ _ h ha := B.mean i h ha
  cov i j _ _ _ h ha := B.cov i j h ha

open scoped ContDiff in
def profile (e : Fin n → ℝ → ℝ) (hs : ∀ i, ContDiff ℝ ∞ (e i))
    (hb : ∀ i, ∃ C, ∀ y, |e i y| ≤ C) : Profile where
  width := n
  e := e
  meas i := (hs i).continuous.measurable
  uniform := by
    choose d hd using hb
    refine ⟨∑ i, |d i|,Finset.sum_nonneg (fun i _ => abs_nonneg _),?_⟩
    exact fun i y => (hd i y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f:=fun i => |d i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
end AnyRank
#check AnyRank.Brownian.driver
#print axioms AnyRank.Brownian.driver
