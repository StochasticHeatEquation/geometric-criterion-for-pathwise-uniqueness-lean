import Unified.Local17.FloorStop
/- Strengthen 24c8b2aa BandDescent to stop on the entire interval.
The last lower edge has slack d above z/2, so left limits at z/2 are covered. -/

/- An arbitrary number of disjoint bands gives all required polynomial
orders from a first absolute moment. No moments beyond the stable index
are imposed on the positive part of the field. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory Unified.Stable
  TopologicalSpace
open scoped Topology NNReal ENNReal
namespace Unified.Local17.Bands

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H : ℝ≥0 → Ω → ℝ} {Y : Ω → ℝ}
    {T : ℝ≥0} {z b d l u v r : ℝ}

noncomputable def bandMeans (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (H : ℝ≥0 → Ω → ℝ) (Y : Ω → ℝ) (T : ℝ≥0) (z b : ℝ) : Prop :=
  ∀ t < T, ∀ l u : ℝ, 0 < l → u ≤ z → ∀ E, MeasurableSet[F t] E →
    (∀ w ∈ E, H t w ∈ Ioo l u) →
      (∫ w in E, max (l-Y w) 0 ∂P) ≤ P.real E * b ∧
      (∫ w in E, Y w ∂P) ≤ P.real E * u

theorem bandStep (ad : Adapted F H) (iy : Integrable Y P)
    (reg : ∀ᵐ w ∂P, IsRightContinuous (fun t => H t w) ∧
      noDown T (fun t => H t w) ∧ z ≤ H 0 w)
    (means : bandMeans P F H Y T z b)
    (vr : 0 < v) (rl : r + d ≤ l) (lr : r ≤ l) (lu : l < u) (uz : u ≤ z) (hl : 0 < l) :
    P.real (visited H T v r) * d ≤ P.real (visited H T l u) * b := by
  let A := visited H T l u
  let B := visited H T v r
  let g (w : Ω) := max (l-Y w) 0
  have ig : Integrable g P := ((integrable_const l).sub iy).sup (integrable_const 0)
  have inc : B ≤ᵐ[P] A := by
    filter_upwards [reg] with w hw
    intro h
    obtain ⟨j,hj,h⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr (denseBandVisit (f:=fun t => H t w) hw.1 hw.2.1 lu
      (uz.trans hw.2.2) hj.le (h.2.le.trans lr))
  have high : (∫ w in A, g w ∂P) ≤ P.real A * b := by
    have cut : (∫ w in A, g w - b ∂P) ≤ 0 := by
      apply visitBound ad (ig.sub (integrable_const b))
      intro t ht E me sub
      simp only [Pi.sub_apply]
      rw [integral_sub ig.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul]
      exact sub_nonpos.mpr (means t ht l u hl uz E me sub).1
    rw [integral_sub ig.integrableOn (integrable_const _),setIntegral_const,smul_eq_mul] at cut
    exact sub_nonpos.mp cut
  have low : P.real B * d ≤ ∫ w in B, g w ∂P := by
    have cut : (∫ w in B, d - g w ∂P) ≤ 0 := by
      apply visitBound ad ((integrable_const d).sub ig)
      intro t ht E me sub
      simp only [Pi.sub_apply]
      have cut := (means t ht v r vr (lr.trans (lu.le.trans uz)) E me sub).2
      have lo : (∫ w in E, l-Y w ∂P) ≤ ∫ w in E, g w ∂P :=
        integral_mono ((integrable_const _).sub iy.integrableOn) ig.integrableOn
          (fun _ => le_max_left _ _)
      rw [integral_sub (integrable_const _) iy.integrableOn,setIntegral_const,smul_eq_mul] at lo
      rw [integral_sub (integrable_const _) ig.integrableOn,setIntegral_const,smul_eq_mul]
      linarith [mul_le_mul_of_nonneg_left rl (measureReal_nonneg (μ:=P) (s:=E))]
    rw [integral_sub (integrable_const _) ig.integrableOn,setIntegral_const,smul_eq_mul] at cut
    exact sub_nonpos.mp cut
  exact low.trans ((setIntegral_mono_set ig.integrableOn
    (ae_of_all _ fun _ => le_max_right _ _) inc).trans high)

theorem bandFloor (ad : Adapted F H) (iy : Integrable Y P)
    (reg : ∀ᵐ w ∂P, IsRightContinuous (fun t => H t w) ∧
      noDown T (fun t => H t w) ∧ z ≤ H 0 w)
    (means : bandMeans P F H Y T z b) (hb : 0 ≤ b) (hz : 0 < z) (n : ℕ) :
    P.real {w | floorStop H T (z/2) w ≤ T} ≤ (b / (z/(4*((n:ℝ)+1)))) ^ n := by
  let d := z / (4*((n:ℝ)+1))
  have pd : 0 < d := by unfold d; positivity
  have bal : d*(4*((n:ℝ)+1)) = z := div_mul_cancel₀ _ (by positivity)
  let L (i : ℕ) := z-(2*(i:ℝ)+1)*d
  let U (i : ℕ) := L i + d
  have gap (i) : L i < U i := lt_add_of_pos_right _ pd
  have top (i) : U i ≤ z := by
    unfold U L
    nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) pd.le]
  have slack (i) (hi : i ≤ n) : z/2+d ≤ L i := by
    unfold L
    nlinarith [mul_le_mul_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr hi) pd.le]
  have bot (i) (hi : i ≤ n) : z/2 ≤ L i :=
    (le_add_of_nonneg_right pd.le).trans (slack i hi)
  have bound (i : ℕ) (hi : i ≤ n) :
      P.real (visited H T (L i) (U i)) ≤ (b/d)^i := by
    induction i with
    | zero =>
      rw [pow_zero]
      exact (measureReal_mono (subset_univ _)).trans_eq (by simp)
    | succ i ih =>
      have le := Nat.le_of_succ_le hi
      have step := bandStep (d:=d) ad iy reg
        means ((half_pos hz).trans_le (bot _ hi)) (r:=U (i+1)) (l:=L i)
        (by unfold U L; push_cast; linarith)
        (by unfold U L; push_cast; linarith) (gap i) (top i)
        ((half_pos hz).trans_le (bot i le))
      rw [pow_succ,← mul_div_assoc]
      exact (le_div_iff₀ pd).mpr (step.trans (mul_le_mul_of_nonneg_right (ih le) hb))
  have inc : {w | floorStop H T (z/2) w ≤ T} ≤ᵐ[P] visited H T (L n) (U n) := by
    filter_upwards [reg] with w hw
    intro hw'
    obtain ⟨s,hs,e⟩ := floor_le.mp hw' d pd
    exact mem_iUnion.mpr (denseBandVisit (f:=fun t => H t w) hw.1 hw.2.1 (gap n)
      ((top n).trans hw.2.2) hs (e.le.trans (slack n le_rfl)))
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae inc)).trans (bound n le_rfl)

theorem bandDescent (ad : Adapted F H) (iy : Integrable Y P)
    (reg : ∀ᵐ w ∂P, IsRightContinuous (fun t => H t w) ∧
      noDown T (fun t => H t w) ∧ z ≤ H 0 w ∧ H T w ≤ Y w)
    (means : bandMeans P F H Y T z b) (hb : 0 ≤ b) (hz : 0 < z) (n : ℕ) :
    P.real {w | Y w ≤ z/2} ≤ (b / (z/(4*((n:ℝ)+1)))) ^ n := by
  have inc : {w | Y w ≤ z/2} ≤ᵐ[P] {w | floorStop H T (z/2) w ≤ T} := by
    filter_upwards [reg] with w hw
    exact fun e => floor_closed le_rfl (hw.2.2.2.trans e)
  exact (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae inc)).trans
    (bandFloor ad iy (reg.mono fun w hw => ⟨hw.1,hw.2.1,hw.2.2.1⟩) means hb hz n)

end Unified.Local17.Bands

#check Unified.Local17.Bands.bandMeans
#print axioms Unified.Local17.Bands.bandMeans
#check Unified.Local17.Bands.bandStep
#print axioms Unified.Local17.Bands.bandStep
#check Unified.Local17.Bands.bandFloor
#print axioms Unified.Local17.Bands.bandFloor
#check Unified.Local17.Bands.bandDescent
#print axioms Unified.Local17.Bands.bandDescent
