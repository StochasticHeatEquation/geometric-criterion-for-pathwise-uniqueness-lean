import Unified.Local16.Test
import Unified.Local16.SignedLimit

/-! A two-sided perturbation of the signed logarithmic kernel on a
predictable set. The likelihood ratio involves its random tilted mass. -/
open MeasureTheory Set Filter Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Test

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] (w : Test a F)
  {g : Ω × Point → ℝ} {t : ℝ≥0} {ω : Ω} {K : ℝ}

def price (r : ℝ) := (1 + Real.exp (1 + |r|)) ^ 2

theorem shifted_jump (hb : ∀ z, |g z| ≤ 1) (r : ℝ) (z) :
    jump ((g + w.delta r) z) ^ 2 ≤ jump (g z) ^ 2 + price r * w.k z := by
  rcases w.binary z with h | h
  · simp [delta, h]
  rw [h, mul_one]
  refine le_trans ?_ (le_add_of_nonneg_left (sq_nonneg _))
  rw [price, ← sq_abs (jump _)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  refine (abs_sub (1:ℝ) (Real.exp (-((g + w.delta r) z)))).trans ?_
  rw [abs_one, abs_of_pos (Real.exp_pos _)]
  exact add_le_add le_rfl (Real.exp_le_exp.mpr
    ((neg_le_abs _).trans (w.shifted_bound hb r z)))

theorem shifted_area (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1)
    (b : Signed.Budget a g t ω K) (r : ℝ) :
    IntegrableOn (fun p => psi ((g + w.delta r) (ω,p))) (before t) (intensity a) ∧
    area a (g + w.delta r) t ω = area a g t ω +
      ((Real.exp r - 1) * w.charge g t ω - r * w.mass t ω) := by
  have hj := (section_int (w.weight_simple hg hb) ω).integrableOn (s := before t)
  have hk := (section_int w.simple ω).integrableOn (s := before t)
  have hu := hj.const_mul (Real.exp r - 1)
  have hv := hk.const_mul r
  unfold area charge mass
  simp_rw [w.shifted_psi]
  refine ⟨b.remainder.add (hu.sub hv), ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub hu hv,
    ← integral_add (g := fun p => (Real.exp r - 1) * w.weight g (ω,p) - r * w.k (ω,p))
      b.remainder (hu.sub hv)]

theorem shifted_budget (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1)
    (b : Signed.Budget a g t ω K) (r : ℝ) :
    Signed.Budget a (g + w.delta r) t ω
      (K + price r * (intensity a).real w.A.carrier) := by
  have hk := (section_int w.simple ω).integrableOn (s := before t)
  have h := b.jumps.add (hk.const_mul (price r))
  have hm : Measurable (fun p => (g + w.delta r) (ω,p)) :=
    (hg.measurable.add (w.delta_simple r).pred.measurable).comp (measurable_prodMk_left (x := ω))
  have hj : IntegrableOn (fun p => jump ((g + w.delta r) (ω,p)) ^ 2)
      (before t) (intensity a) := by
    refine h.mono' (((measurable_const (a := (1:ℝ))).sub hm.neg.exp).pow_const
      (2 : ℕ)).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact w.shifted_jump hb r (ω,p)
  refine ⟨(w.shifted_area hg hb b r).1, hj, (integral_mono hj h
    (fun p => w.shifted_jump hb r (ω,p))).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add b.jumps (hk.const_mul _), integral_const_mul]
  have hle := w.section_bound w.bound w.supp t ω
  rw [one_mul, Real.norm_eq_abs] at hle
  exact add_le_add b.cap (mul_le_mul_of_nonneg_left (le_of_abs_le hle) (sq_nonneg _))

variable [F.IsComplete P] (D : MarkedPRM a P F)

theorem shifted_compensated (hg : MarkedPredictable F g) (L : Localization a P F g) (r : ℝ) :
    Compensated D (g + w.delta r) (D.integral L.cost_finite hg + D.value (w.delta r)) :=
  ⟨g,w.delta r,rfl,hg,(w.delta_simple r).pred,w.delta_one r P,L,_,
    ae_of_all _ (D.integral_cadlag L.cost_finite hg),
    (D.integral_spec L.cost_finite hg).localized_eq hg L, ae_of_all _ fun _ _ => rfl⟩

theorem perturb (hg : MarkedPredictable F g) (hb : ∀ z, |g z| ≤ 1)
    (L : Localization a P F g) (hc : ∀ ω, Signed.Budget a g t ω K) (r : ℝ) :
    let Z := Laplace.density a g (D.integral L.cost_finite hg) t
    let W := fun ω => Z ω * Real.exp (r * w.count D t ω - (Real.exp r - 1) * w.charge g t ω)
    Integrable W P ∧ (∫ ω, W ω ∂P) = 1 := by
  intro Z W
  have hi := w.shifted_compensated D hg L r
  have hx := w.shifted_bound hb r
  have hu := ae_of_all P fun ω => w.shifted_budget hg hb (hc ω) r
  have he : W = Laplace.density a (g + w.delta r)
      (D.integral L.cost_finite hg + D.value (w.delta r)) t := by
    funext ω
    simp only [W, Z, Laplace.density, Pi.add_apply, w.value_delta,
      (w.shifted_area hg hb (hc ω) r).2, ← Real.exp_add]
    congr 1
    ring
  rw [he]
  exact ⟨(Signed.limit hi hx hu).1, by simpa using Signed.initial hi hx hu MeasurableSet.univ⟩

end Unified.Local16.Test
