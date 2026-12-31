import Unified.L15Boundary.RowMean

/-! Symmetrization of the ordered far-pair estimate. Near pairs also
include e=f. The right side always retains the earlier terminal mass. -/

open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.PairFive

variable {ι : Type*} [Fintype ι] {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {C B R A p β ℓ h a q H : ℝ}
    {F : Filtration ℝ≥0 m} {w I J : ι → Ω → ℝ} {t x : ι → ℝ}

/-- The right hand side and order agree with far-rectangle-pair-proof.
J e is the value M_e(2). The same B, exponent and cutoff serve all pairs. -/
def FarPairs (P : Measure Ω) (t x : ι → ℝ) (w I J : ι → Ω → ℝ) (B ℓ p A : ℝ) : Prop :=
  ∀ e f, t e ≤ t f → ℓ < distance t x e f →
    (∫ u, w e u / B * (w f u / B) * I e u * I f u ∂P) ≤
      A * (min 1 (distance t x e f))^(-p) *
        (∫ u, w e u / B * w f u * J e u ∂P)

theorem ordered_far (far : FarPairs P t x w I J B ℓ p A)
    (e f : ι) (ord : t e ≤ t f) (sep : ℓ < distance t x e f) :
    (∫ u, weighted B w I e u * weighted B w I f u ∂P) ≤
      A * charge P w (weighted B w J) (fun i j => farPrice ℓ p (distance t x i j)) e f := by
  have left (u) : weighted B w I e u * weighted B w I f u =
      w e u / B * (w f u / B) * I e u * I f u := by unfold weighted; ring
  have right (u) : weighted B w J e u * w f u =
      w e u / B * w f u * J e u := by unfold weighted; ring
  unfold charge
  simp_rw [left,right,farPrice,if_pos sep]
  simpa only [mul_assoc] using far e f ord sep

theorem weighted_nn (hb : 0 < B) (bw : ∀ f, ∀ᵐ u ∂P, 0 ≤ w f u ∧ w f u ≤ B)
    (nn : ∀ e, ∀ᵐ u ∂P, 0 ≤ J e u) (e : ι) :
    ∀ᵐ u ∂P, 0 ≤ weighted B w J e u := by
  filter_upwards [bw e,nn e] with u hw hj
  exact mul_nonneg (div_nonneg hw.1 hb.le) hj

theorem weighted_bd (hb : 0 < B) (bw : ∀ f, ∀ᵐ u ∂P, 0 ≤ w f u ∧ w f u ≤ B)
    (bi : ∀ e, ∀ᵐ u ∂P, 0 ≤ I e u ∧ I e u ≤ 1) (e : ι) :
    ∀ᵐ u ∂P, 0 ≤ weighted B w I e u ∧ weighted B w I e u ≤ 1 := by
  filter_upwards [bw e,bi e] with u hw hi
  have nn := div_nonneg hw.1 hb.le
  exact ⟨mul_nonneg nn hi.1,(mul_le_of_le_one_right nn hi.2).trans
    ((div_le_one hb).mpr hw.2)⟩

theorem pair_charge (hb : 0 < B) (hl : 0 < ℓ) (ha : 0 ≤ A)
    (mw : ∀ e, Measurable (w e)) (bw : ∀ e, ∀ᵐ u ∂P, 0 ≤ w e u ∧ w e u ≤ B)
    (bi : ∀ e, ∀ᵐ u ∂P, 0 ≤ I e u ∧ I e u ≤ 1)
    (nj : ∀ e, ∀ᵐ u ∂P, 0 ≤ J e u)
    (iz : ∀ e, Integrable (weighted B w I e) P)
    (far : FarPairs P t x w I J B ℓ p A) (e f : ι) :
    let N := charge P w (weighted B w I) (fun i j => nearPrice ℓ B (distance t x i j))
    let V := charge P w (weighted B w J) (fun i j => farPrice ℓ p (distance t x i j))
    (∫ u, weighted B w I e u * weighted B w I f u ∂P) ≤
      N e f + A * (V e f + V f e) := by
  let z := weighted B w I
  let y := weighted B w J
  let N := charge P w z (fun i j => nearPrice ℓ B (distance t x i j))
  let V := charge P w y (fun i j => farPrice ℓ p (distance t x i j))
  have bz := weighted_bd hb bw bi
  have nn : 0 ≤ N e f := by
    unfold N charge
    apply mul_nonneg (near_nn hb _ _)
    refine integral_nonneg_of_ae ?_
    filter_upwards [bz e,bw f] with u hu hv
    exact mul_nonneg hu.1 hv.1
  have vn (i j : ι) : 0 ≤ V i j := by
    unfold V charge
    apply mul_nonneg (far_nn hl _ _)
    refine integral_nonneg_of_ae ?_
    filter_upwards [weighted_nn hb bw nj i,bw j] with u hu hv
    exact mul_nonneg hu hv.1
  change (∫ u, z e u * z f u ∂P) ≤ N e f + A * (V e f + V f e)
  rcases le_or_gt (distance t x e f) ℓ with close | sep
  · refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg ha (add_nonneg (vn e f) (vn f e))))
    change _ ≤ nearPrice ℓ B (distance t x e f) * (∫ u, z e u * w f u ∂P)
    rw [nearPrice,if_pos close,← integral_const_mul]
    have i₁ : Integrable (fun u => z e u * z f u) P :=
      (iz e).mul_bdd (iz f).aestronglyMeasurable
        ((bz f).mono fun u hu => (Real.norm_of_nonneg hu.1).le.trans hu.2)
    have i₂ : Integrable (fun u => z e u * w f u) P :=
      (iz e).mul_bdd (mw f).aestronglyMeasurable
        ((bw f).mono fun u hu => (Real.norm_of_nonneg hu.1).le.trans hu.2)
    refine integral_mono_ae i₁ (i₂.const_mul _) ?_
    filter_upwards [bz e,bw f,bi f] with u hu hv hi
    have low : z f u ≤ w f u / B :=
      mul_le_of_le_one_right (div_nonneg hv.1 hb.le) hi.2
    exact (mul_le_mul_of_nonneg_left low hu.1).trans_eq (by
      change z e u * (w f u / B) = B⁻¹ * (z e u * w f u)
      ring)
  · refine le_trans ?_ (le_add_of_nonneg_left nn)
    rcases le_total (t e) (t f) with ord | ord
    · exact (ordered_far far e f ord sep).trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (vn f e)) ha)
    · have sep' : ℓ < distance t x f e := by rwa [distance_symm t x f e]
      have sw (u) : z e u * z f u = z f u * z e u := mul_comm _ _
      simp_rw [sw]
      exact (ordered_far far f e ord sep').trans
        (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (vn e f)) ha)

end SHEUnified.PairFive
