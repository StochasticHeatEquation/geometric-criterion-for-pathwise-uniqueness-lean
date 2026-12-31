import G19DRecovery
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.PathSpace
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ}
    [IsProbabilityMeasure Q] {J : Filtration ℝ≥0 l} {p : Λ → Ω}
    {a : Stable.Index} {γ : ℝ} {μ : FiniteMeasure ℝ}
    {U : Paths.Process Ω} {u : Paths.Field Ω}

variable {α : ℝ} {v : Paths.Field Ω}

/-- Weights for the two source noises. On the zero set the first noise is retained. -/
def weights (α γ : ℝ) (x z : ℝ≥0) : ℝ × ℝ :=
  let c := ((x:ℝ)+z)^γ
  (if c = 0 then 1 else (x:ℝ)^γ / c,(rootAmp α (α*γ) x z:ℝ) / c)

theorem normalized (ha : 0 < α) (hg : 1/α ≤ γ) (x z : ℝ≥0) :
    let r := weights α γ x z
    let c := ((x:ℝ)+z)^γ
    0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1^α + r.2^α = 1 ∧
      c * r.1 = (x:ℝ)^γ ∧ c * r.2 = (rootAmp α (α*γ) x z:ℝ) := by
  let c := ((x:ℝ)+z)^γ
  let d := (rootAmp α (α*γ) x z:ℝ)
  let b := (x:ℝ)^γ
  have hc : 0 ≤ c := Real.rpow_nonneg (by positivity) _
  have hb : 0 ≤ b := Real.rpow_nonneg x.coe_nonneg _
  have hd : 0 ≤ d := NNReal.coe_nonneg _
  have sum : b^α+d^α = c^α := by
    unfold b d c
    rw [← Real.rpow_mul x.coe_nonneg,← Real.rpow_mul (add_nonneg x.coe_nonneg z.coe_nonneg),
      mul_comm γ α,(coefficient_exact ha hg x z).1]
    ring
  change 0 ≤ (if c = 0 then (1:ℝ) else b/c) ∧ 0 ≤ d/c ∧
    (if c = 0 then (1:ℝ) else b/c)^α+(d/c)^α = 1 ∧
    c * (if c = 0 then (1:ℝ) else b/c) = b ∧ c*(d/c) = d
  by_cases h : c = 0
  · rw [h, Real.zero_rpow ha.ne'] at sum
    have e₁ : b = 0 := by
      by_contra ne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne hb (Ne.symm ne)) α
      linarith [Real.rpow_nonneg hd α]
    have e₂ : d = 0 := by
      by_contra ne
      have := Real.rpow_pos_of_pos (lt_of_le_of_ne hd (Ne.symm ne)) α
      linarith [Real.rpow_nonneg hb α]
    simp [h,e₁,e₂,Real.zero_rpow ha.ne']
  rw [if_neg h]
  refine ⟨div_nonneg hb hc,div_nonneg hd hc,?_,mul_div_cancel₀ b h,mul_div_cancel₀ d h⟩
  rw [Real.div_rpow hb hc,Real.div_rpow hd hc,← add_div,sum,
    div_self (Real.rpow_pos_of_pos (lt_of_le_of_ne hc (Ne.symm h)) α).ne']

def leftWeight (α γ : ℝ) (u v : Paths.Field Ω) (s : ℝ≥0) (w : Ω) (y : ℝ) : ℝ :=
  (weights α γ (u s w y) (v s w y)).1

def rightWeight (α γ : ℝ) (u v : Paths.Field Ω) (s : ℝ≥0) (w : Ω) (y : ℝ) : ℝ :=
  (weights α γ (u s w y) (v s w y)).2

theorem weights_pred (pu : Paths.PredictableField F.predictable u)
    (pv : Paths.PredictableField F.predictable v) (α γ : ℝ) :
    PredictableField F (leftWeight α γ u v) ∧ PredictableField F (rightWeight α γ u v) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  let x := fun p : (ℝ≥0 × Ω) × ℝ => u p.1.1 p.1.2 p.2
  let z := fun p : (ℝ≥0 × Ω) × ℝ => v p.1.1 p.1.2 p.2
  have mx : Measurable x := pu
  have mz : Measurable z := pv
  have mc := ((NNReal.continuous_coe.measurable.comp mx).add
    (NNReal.continuous_coe.measurable.comp mz)).pow_const γ
  have mb := (NNReal.continuous_coe.measurable.comp mx).pow_const γ
  have md := NNReal.continuous_coe.measurable.comp (amp_meas mx mz α (α*γ))
  exact ⟨Measurable.ite (measurableSet_eq_fun mc (measurable_const (a:=(0:ℝ))))
    (measurable_const (a:=(1:ℝ))) (mb.div mc),md.div mc⟩

theorem weighted_white (hg : 1/(2:ℝ) ≤ γ) (f : ℝ≥0 × ℝ → ℝ) (u v : Paths.Field Ω)
    (s : ℝ≥0) (w : Ω) (y : ℝ) :
    Gaussian.integrand γ (u+v) f s w y * leftWeight 2 γ u v s w y =
      Gaussian.integrand γ u f s w y ∧
    Gaussian.integrand γ (u+v) f s w y * rightWeight 2 γ u v s w y =
      Gaussian.integrand 1 (source 2 γ u v) f s w y := by
  obtain ⟨_,_,_,e,d⟩ := normalized (by norm_num : (0:ℝ)<2) hg (u s w y) (v s w y)
  simp only [Gaussian.integrand,Pi.add_apply,NNReal.coe_add,leftWeight,rightWeight,
    mul_assoc,e,d,Real.rpow_one,source]
  <;> simp

def scaleMark (r : ℝ≥0 → Ω → ℝ → ℝ) (w : Ω) (q : Point) : Point :=
  (q.1,q.2.1,r q.1 w q.2.1 * q.2.2)

theorem weighted_marked (ha : 0 < α) (hg : 1/α ≤ γ) (f : ℝ → ℝ)
    (u v : Paths.Field Ω) (w : Ω) (q : Point) :
    markField γ (u+v) f w (scaleMark (leftWeight α γ u v) w q) = markField γ u f w q ∧
    markField γ (u+v) f w (scaleMark (rightWeight α γ u v) w q) =
      markField 1 (source α γ u v) f w q := by
  obtain ⟨h,k,_,e,d⟩ := normalized ha hg (u q.1 w q.2.1) (v q.1 w q.2.1)
  have aux {r : ℝ} (hr : 0 ≤ r) : max (r*q.2.2) 0 = r * max q.2.2 0 := by
    rcases le_total q.2.2 0 with ht | ht
    · rw [max_eq_right ht,mul_zero,max_eq_right (mul_nonpos_of_nonneg_of_nonpos hr ht)]
    rw [max_eq_left ht,max_eq_left (mul_nonneg hr ht)]
  simp only [markField,scaleMark,Pi.add_apply,NNReal.coe_add,leftWeight,rightWeight,
    aux h,aux k,← mul_assoc,Real.rpow_one,source]
  constructor
  · rw [mul_assoc _ _ (weights _ _ _ _).1,e]
  rw [mul_assoc _ _ (weights _ _ _ _).2,d]

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.weights
#print axioms SHEUnified.Group19.Triangle.weights
#check @SHEUnified.Group19.Triangle.normalized
#print axioms SHEUnified.Group19.Triangle.normalized
#check @SHEUnified.Group19.Triangle.leftWeight
#print axioms SHEUnified.Group19.Triangle.leftWeight
#check @SHEUnified.Group19.Triangle.rightWeight
#print axioms SHEUnified.Group19.Triangle.rightWeight
#check @SHEUnified.Group19.Triangle.weights_pred
#print axioms SHEUnified.Group19.Triangle.weights_pred
#check @SHEUnified.Group19.Triangle.weighted_white
#print axioms SHEUnified.Group19.Triangle.weighted_white
#check @SHEUnified.Group19.Triangle.scaleMark
#print axioms SHEUnified.Group19.Triangle.scaleMark
#check @SHEUnified.Group19.Triangle.weighted_marked
#print axioms SHEUnified.Group19.Triangle.weighted_marked
