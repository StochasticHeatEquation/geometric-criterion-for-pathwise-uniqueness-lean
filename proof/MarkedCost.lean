import StablePass

/-! An isometry estimate on the given PRM, including the compensation drift
on the common finite space-time strip. Neither law coupling nor convergence
of the stochastic integrals is a hypothesis. -/
noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    {S : Strip} {K T ξ γ : ℝ} {A : Set ℝ}
    {f g : ℝ≥0 → Ω → ℝ → ℝ} {u : ℕ → ℝ≥0 → Ω → ℝ → ℝ}

local instance : SigmaFinite clockMeasure :=
  SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

def high (a : Stable.Index) (K : ℝ) := ∫ z in Set.Ioi K, z ∂Stable.marks a

def variance (a : Stable.Index) (K : ℝ) (S : Strip) :=
  2 * ((∫ z, markCut K z ^ 2 ∂Stable.marks a) + high a K ^ 2 * S.area.real Set.univ)

theorem variance_nn (a : Stable.Index) (K : ℝ) (S : Strip) : 0 ≤ variance a K S :=
  mul_nonneg (by norm_num) (add_nonneg (integral_nonneg fun z => sq_nonneg _)
    (mul_nonneg (sq_nonneg _) measureReal_nonneg))

def truncatedValue (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P)) :=
  D.predictableIntegral (stamped_pred K p) (stamped_L2 a hK p i) -
    high a K • driftLp (strip_L2 (strip_le S) i)

theorem norm_sum_square {E : Type*} [NormedAddCommGroup E] (x y : E) :
    ‖x-y‖^2 ≤ 2 * (‖x‖^2 + ‖y‖^2) :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le x y) 2).trans
    (by nlinarith only [sq_nonneg (‖x‖-‖y‖)])

theorem strip_square (S : Strip) (hi : MemLp (plain f) 2 (baseMeasure P)) :
    (∫ z, unmarked f z ^ 2 ∂P.prod S.area) ≤ ∫ z, plain f z ^ 2 ∂baseMeasure P := by
  let e := (measurePreserving_prodAssoc P clockMeasure (volume : Measure ℝ))
  have he := MeasurePreserving.symm MeasurableEquiv.prodAssoc e
  exact (integral_mono_measure (Measure.prod_mono (le_rfl (a := P)) (strip_le S))
    (ae_of_all _ fun _ => sq_nonneg _) (hi.comp_measurePreserving he).integrable_sq).trans_eq
      (he.integral_comp' (fun z => plain f z ^ 2))

set_option maxHeartbeats 600000 in
theorem truncated_bound (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (p : PredictableField F f) (q : PredictableField F g)
    (i : MemLp (plain f) 2 (baseMeasure P)) (j : MemLp (plain g) 2 (baseMeasure P)) :
    ‖truncatedValue D S hK p i - truncatedValue D S hK q j‖ ^ 2 ≤
      variance a K S * ∫ z, (plain f z - plain g z)^2 ∂baseMeasure P := by
  let d := fun t ω y => f t ω y - g t ω y
  have hi : MemLp (plain d) 2 (baseMeasure P) := i.sub j
  have h₁ := marked_difference D (stamped_pred K p) (stamped_pred K q)
    (stamped_L2 a hK p i) (stamped_L2 a hK q j)
  have h₂ := stamped_energy P a K d
  have h₃ := average_bound ((strip_L2 (strip_le S) i).sub (strip_L2 (strip_le S) j))
  have h₄ := mul_le_mul_of_nonneg_left (strip_square S hi) (measureReal_nonneg (μ := S.area)
    (s := Set.univ))
  have h₅ : ‖driftLp (strip_L2 (strip_le S) i) - driftLp (strip_L2 (strip_le S) j)‖ ^ 2 ≤
      S.area.real Set.univ * ∫ z, (plain f z - plain g z)^2 ∂baseMeasure P := by
    rw [average_sub]
    exact h₃.trans h₄
  unfold truncatedValue
  rw [sub_sub_sub_comm, ← smul_sub]
  refine (norm_sum_square _ _).trans ?_
  rw [h₁, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  simp only [d, stamped, sub_mul, plain] at h₂
  simp only [stamped, plain] at h₅ ⊢
  rw [h₂]
  exact (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h₅ (sq_nonneg (high a K))))
    (show (0:ℝ) ≤ 2 by norm_num)).trans_eq (by unfold variance; ring)

/-- A row of the actual centered truncated equation. The kernel may be
unbounded in the time variable, hence it is put in the integrand itself. -/
def Read (D : Stable.MarkedPRM a P F) (S : Strip) (hK : 0 < K)
    (Z : Ω → ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∃ (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P)),
    Z =ᵐ[P] ⇑(truncatedValue D S hK p i)

theorem reads_bound {hK : 0 < K} {X Y : Ω → ℝ} {d : ℝ}
    (hx : Read D S hK X f) (hy : Read D S hK Y g) :
    (∫ ω, (d + X ω - Y ω)^2 ∂P) ≤ 2*d^2 +
      2 * variance a K S * ∫ z, (plain f z - plain g z)^2 ∂baseMeasure P := by
  obtain ⟨p,i,hx⟩ := hx
  obtain ⟨q,j,hy⟩ := hy
  let B := truncatedValue D S hK p i - truncatedValue D S hK q j
  have h : (∫ ω, (d + X ω - Y ω)^2 ∂P) = ∫ ω, (d + B ω)^2 ∂P := by
    refine integral_congr_ae ?_
    filter_upwards [hx,hy,Lp.coeFn_sub (truncatedValue D S hK p i)
      (truncatedValue D S hK q j)] with ω h₁ h₂ h₃
    simp only [B, h₁, h₂, h₃, Pi.sub_apply, add_sub_assoc]
  rw [h]
  have h' : (∫ ω, (d + B ω)^2 ∂P) ≤ ∫ ω, 2*d^2 + 2*(B ω)^2 ∂P := by
    refine integral_mono ((memLp_const d).add (Lp.memLp B)).integrable_sq
      ((integrable_const _).add ((Lp.memLp B).integrable_sq.const_mul _)) ?_
    intro ω
    change (d + B ω)^2 ≤ 2*d^2 + 2*(B ω)^2
    nlinarith only [sq_nonneg (d-B ω)]
  rw [integral_add (integrable_const _) ((Lp.memLp B).integrable_sq.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, ← lp_square] at h'
  refine h'.trans ?_
  rw [mul_assoc 2 (variance a K S)]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (truncated_bound D S hK p q i j) (by norm_num))

end Unified.Theory12.DC30
end

#check Unified.Theory12.DC30.variance_nn
#print axioms Unified.Theory12.DC30.variance_nn
#check Unified.Theory12.DC30.strip_square
#print axioms Unified.Theory12.DC30.strip_square
#check Unified.Theory12.DC30.truncated_bound
#print axioms Unified.Theory12.DC30.truncated_bound
#check Unified.Theory12.DC30.reads_bound
#print axioms Unified.Theory12.DC30.reads_bound
