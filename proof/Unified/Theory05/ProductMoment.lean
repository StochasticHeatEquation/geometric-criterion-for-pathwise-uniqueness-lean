import Unified.Theory05.WalshWeights
import Mathlib.Probability.Moments.MGFAnalytic

noncomputable section
namespace Theory05.Walsh
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Theory05.Levy
open scoped NNReal ENNReal
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {d : ℕ}

variable {Y : ℝ≥0 → Ω → ℝ} {q : ℝ≥0 → ℝ}

def probe (Y : ℝ≥0 → Ω → ℝ) (q : ℝ≥0 → ℝ) (a : ℝ) (t : ℝ≥0) (ω : Ω) :=
  Real.exp (a * Y t ω - a^2 * q t / 2)

def discount (b a : ℝ) := Real.exp (-(a^2) * b / 2)

theorem discount_deriv (b a : ℝ) :
    HasDerivAt (discount b) (-a * b * discount b a) a := by
  have h := (((((hasDerivAt_id' a).pow 2).neg).mul_const b).div_const 2).exp
  convert! h using 1
  simp only [discount,Pi.neg_apply,Pi.pow_apply]
  ring

theorem probe_moment {X : Ω → ℝ} {b : ℝ}
    (hi : ∀ a : ℝ, Integrable (fun ω => Real.exp (a * X ω)) P) :
    let g := fun a => discount b a * mgf X P a
    deriv g 0 = ∫ ω, X ω ∂P ∧ deriv (deriv g) 0 = ∫ ω, X ω ^ 2 - b ∂P := by
  have hc (a : ℝ) : a ∈ interior (integrableExpSet X P) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall hi)
  have hd : deriv (fun a => discount b a * mgf X P a) = fun a =>
      -a * b * discount b a * mgf X P a + discount b a * deriv (mgf X P) a := by
    funext a
    rw [deriv_mgf (hc a)]
    exact ((discount_deriv b a).mul (hasDerivAt_mgf (hc a))).deriv
  have h₂ : HasDerivAt (deriv (mgf X P)) (∫ ω, X ω ^ 2 ∂P) 0 := by
    simpa using hasDerivAt_iteratedDeriv_mgf (hc 0) 1
  have h₁ := hasDerivAt_mgf (hc 0)
  have h₀ := discount_deriv b 0
  have hh := (((((hasDerivAt_id' (0:ℝ)).neg.mul_const b).mul h₀).mul h₁).add
    (h₀.mul h₂)).deriv
  have : IsFiniteMeasure P := by
    simpa [integrable_const_iff] using hi 0
  dsimp only
  rw [hd]
  erw [hh]
  rw [integral_sub (integrable_pow_of_mem_interior_integrableExpSet (hc 0) 2)
    (integrable_const _),deriv_mgf_zero (hc 0)]
  simp only [Pi.mul_apply,Pi.neg_apply,deriv_mgf_zero (hc 0)]
  simp [discount,mgf,integral_const,smul_eq_mul]
  ring

variable [IsProbabilityMeasure P]

theorem moments (ha : Adapted F Y)
    (hm : ∀ a, Martingale (probe Y q a) F P) :
    Martingale Y F P ∧ Martingale (fun t ω => Y t ω ^ 2 - q t) F P := by
  have hi (t : ℝ≥0) (a : ℝ) : Integrable (fun ω => Real.exp (a * Y t ω)) P := by
    refine ((hm a).integrable t |>.const_mul (Real.exp (a^2 * q t / 2))).congr ?_
    exact ae_of_all _ fun ω => by simp [probe,← Real.exp_add]
  have hc (t : ℝ≥0) : 0 ∈ interior (integrableExpSet (Y t) P) :=
    mem_interior_iff_mem_nhds.mpr (Eventually.of_forall (hi t))
  have h₁ (t) := integrable_of_mem_interior_integrableExpSet (hc t)
  have h₂ (t) := (integrable_pow_of_mem_interior_integrableExpSet (hc t) 2).sub
    (integrable_const (q t))
  have he {s t : ℝ≥0} (hst : s ≤ t) {A : Set Ω} (hA : MeasurableSet[F s] A) :
      (∫ ω in A, Y s ω ∂P) = (∫ ω in A, Y t ω ∂P) ∧
      (∫ ω in A, Y s ω ^ 2 - q s ∂P) = ∫ ω in A, Y t ω ^ 2 - q t ∂P := by
    have hd (u : ℝ≥0) := probe_moment (P := P.restrict A) (X := Y u) (b := q u)
      (fun a => (hi u a).integrableOn)
    have hx (u : ℝ≥0) (a : ℝ) :
        discount (q u) a * mgf (Y u) (P.restrict A) a = ∫ ω in A, probe Y q a u ω ∂P := by
      rw [mgf,← integral_const_mul]
      apply integral_congr_ae
      refine ae_of_all _ fun ω => ?_
      simp only [discount,probe]
      rw [← Real.exp_add]
      congr 1
      ring
    have eq : (fun a => discount (q s) a * mgf (Y s) (P.restrict A) a) =
        (fun a => discount (q t) a * mgf (Y t) (P.restrict A) a) := by
      funext a
      rw [hx,hx,(hm a).setIntegral_eq hst hA]
    rw [← (hd s).1,← (hd s).2,eq]
    exact hd t
  refine ⟨⟨fun t => (ha t).stronglyMeasurable,fun {s t} hst => ?_⟩,
    ⟨fun t => (((ha t).pow_const 2).sub measurable_const).stronglyMeasurable,
      fun {s t} hst => ?_⟩⟩
  · exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) (h₁ t)
      (fun _ _ _ => (h₁ s).integrableOn) (fun _ hA _ => (he hst hA).1)
      (ha s).aestronglyMeasurable).symm
  · exact (ae_eq_condExp_of_forall_setIntegral_eq (F.le _) (h₂ t)
      (fun _ _ _ => (h₂ s).integrableOn) (fun _ hA _ => (he hst hA).2)
      (((ha s).pow_const 2).sub measurable_const).aestronglyMeasurable).symm

#print axioms moments
end Theory05.Walsh
