import L10A2.Apply

/-! A1 adapter for one arbitrary finite start in the original nonnegative-time coordinates. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g u v b : Pt → ℝ} {M N : Measure Pt}

open SHEUnified.R2

/-- One unrestricted finite positive initial measure, one lag, one
bounded Borel terminal test. At positive lag the free row has argument
y-x. The two heat-kernel orientations agree by heatKernel_neg. -/
def OneMass (D : Dom) (r : ℝ) (T : ℝ≥0) : Prop :=
  ∀ S : ℝ≥0, S ≤ T → ∀ s : ℝ≥0, s < S → ∀ μ : FiniteMeasure ℝ,
    ∀ φ : ℝ → ℝ, BTest φ →
    massRead (endpoint D S φ) s μ =
      Real.exp (-r * ((S:ℝ)-s)) * massRead (endpoint D S φ) s μ +
        r * ∫ z, (if s < z.1 then Real.exp (-r * ((z.1:ℝ)-s)) *
          (∫ y, row D ((z.1:ℝ)-s,y) z.2 ∂μ.toMeasure) else 0) *
          endpoint D S φ z ∂box S univ

theorem exp_test (D : Dom) (r : ℝ) {S s : ℝ≥0} (hs : s < S) (φ : ℝ → ℝ) (x : ℝ) :
    test D r S φ ((s:ℝ),x) = Real.exp (-r * ((S:ℝ)-s)) * endpoint D S φ (s,x) := by
  have he : 0 ≤ (s:ℝ) ∧ (s:ℝ) < S := ⟨s.coe_nonneg,NNReal.coe_lt_coe.mpr hs⟩
  rw [← endpoint_past D φ (s,x) hs]
  simp only [test,k,ite_eq_left he,neg_zero,zero_mul,Real.exp_zero,one_mul,mul_assoc,
    integral_const_mul]

theorem point_history (D : Dom) (r : ℝ) (S s : ℝ≥0) (x : ℝ) (hf : BTest φ) :
    back D r S (test D 0 S φ) ((s:ℝ),x) =
      ∫ z, (if s < z.1 then Real.exp (-r * ((z.1:ℝ)-s)) * row D ((z.1:ℝ)-s,x) z.2 else 0) *
        endpoint D S φ z ∂box S univ := by
  have hm : Measurable (fun p : Pt => k D r ((s:ℝ),x) p * test D 0 S φ p) :=
    ((k_meas D r).comp measurable_prodMk_left).mul (test_bt D le_rfl S hf).1
  have hmap : (box S univ).map liftPoint = strip S := real_time_strip S
  rw [back,← hmap,integral_map lift_meas.aemeasurable hm.aestronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [box_strict S] with z hz
  have ht : test D 0 S φ (liftPoint z) = endpoint D S φ z := endpoint_past D φ z hz
  rw [ht]
  simp only [k,liftPoint,Prod.map,s.coe_nonneg,true_and,NNReal.coe_lt_coe,id_eq]

theorem single_of_oneMass (h : OneMass D r T) : Single D r T := by
  intro S hS φ hf q hq ht
  let s : ℝ≥0 := ⟨q.1,hq⟩
  have hs : s < S := NNReal.coe_lt_coe.mp ht
  let μ : FiniteMeasure ℝ := ⟨Measure.dirac q.2,inferInstance⟩
  have he := h S hS s hs μ φ hf
  have hm : massRead (endpoint D S φ) s μ = endpoint D S φ (s,q.2) := by
    change (∫ y, endpoint D S φ (s,y) ∂Measure.dirac q.2) = _
    rw [integral_dirac]
  have hrow (z : ℝ≥0 × ℝ) :
      (∫ y, row D ((z.1:ℝ)-s,y) z.2 ∂μ.toMeasure) = row D ((z.1:ℝ)-s,q.2) z.2 := by
    change (∫ y, row D ((z.1:ℝ)-s,y) z.2 ∂Measure.dirac q.2) = _
    rw [integral_dirac]
  simp only [hm,hrow] at he
  change test D 0 S φ ((s:ℝ),q.2) = test D r S φ ((s:ℝ),q.2) +
    r * back D r S (test D 0 S φ) ((s:ℝ),q.2)
  rw [endpoint_past D φ (s,q.2) hs,exp_test D r hs,point_history D r S s _ hf]
  exact he

end Unified.Theory11.BandClosure.A2
end
