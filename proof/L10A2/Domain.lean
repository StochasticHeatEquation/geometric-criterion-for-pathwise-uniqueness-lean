import Unified.Theory10.KilledDual
import Unified.Theory10.BoundClass
import Unified.Theory07.Wiener
import Unified.Duhamel
import Unified.Clock

/-! Heat densities on the line and inside an actual Window. The time diagonal is omitted here. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Theory11.BandClosure.A2
open Unified Unified.Theory10 Unified.Theory07.Killing
set_option maxHeartbeats 800000

abbrev Pt := ℝ × ℝ
abbrev Dom := Option Window
abbrev times (T : ℝ≥0) := (volume : Measure ℝ).restrict (Ioc 0 (T:ℝ))
abbrev strip (T : ℝ≥0) := (times T).prod (volume : Measure ℝ)

theorem strip_eq (T : ℝ≥0) : strip T = Clock.spaceTime T := rfl

def area (D : Dom) : Window := D.getD whole

def nested (D E : Dom) : Prop := (area D).V ⊆ (area E).V

def row : Dom → Lag → ℝ → ℝ
  | none, q, y => heatKernel q.1 (q.2-y)
  | some V, q, y => V.density Wiener q y

def k (D : Dom) (r : ℝ) (q p : Pt) : ℝ :=
  if 0 ≤ q.1 ∧ q.1 < p.1 then
    Real.exp (-r * (p.1 - q.1)) * row D (p.1-q.1,q.2) p.2 else 0

def test (D : Dom) (r t : ℝ) (f : ℝ → ℝ) (q : Pt) : ℝ :=
  ∫ y, k D r q (t,y) * f y

def back (D : Dom) (r : ℝ) (T : ℝ≥0) (f : Pt → ℝ) (q : Pt) : ℝ :=
  ∫ p, k D r q p * f p ∂strip T

variable {D E : Dom} {q : Pt} {r t B : ℝ} {T : ℝ≥0}
    {φ : ℝ → ℝ} {f g : Pt → ℝ}

theorem row_meas (D : Dom) : Measurable (Function.uncurry (row D)) := by
  cases D with
  | some V => exact V.density_meas Wiener
  | none =>
    change Measurable (fun z : Lag × ℝ => heatKernel z.1.1 (z.1.2-z.2))
    unfold heatKernel
    apply Measurable.ite (measurableSet_lt measurable_const measurable_fst.fst) _ measurable_const
    fun_prop

theorem row_nn (D : Dom) (p : Lag) (y : ℝ) : 0 ≤ row D p y := by
  cases D with
  | none => exact heatKernel_nonneg _ _
  | some V => exact V.density_nonneg Wiener p y

theorem row_le (D : Dom) (p : Lag) (y : ℝ) :
    row D p y ≤ heatKernel p.1 (p.2-y) := by
  cases D with
  | none => exact le_rfl
  | some V => exact V.density_le Wiener p y

theorem row_int (D : Dom) (p : Lag) (hp : 0 < p.1) : Integrable (row D p) := by
  refine (integrable_heatKernel_sub hp p.2).mono' ((row_meas D).comp
    (measurable_prodMk_left (x := p))).aestronglyMeasurable ?_
  filter_upwards with y
  rw [Real.norm_of_nonneg (row_nn _ _ _)]
  exact row_le D p y

theorem row_law (D : Dom) (p : Lag) (hp : 0 < p.1) (φ : ℝ → ℝ) :
    (∫ y, row D p y * φ y) = ∫ y, φ y ∂(area D).trans Wiener p := by
  symm
  cases D with
  | some V =>
    exact Window.integrate_row (V.density_row Wiener p) (V.density_nonneg Wiener p)
      (V.density_law Wiener Wiener_brownian p hp) φ
  | none =>
    change (∫ y, φ y ∂whole.trans Wiener p) = ∫ y, heatKernel p.1 (p.2-y) * φ y
    refine Window.integrate_row (Window.heat_row p hp) (fun y => heatKernel_nonneg _ _) ?_ φ
    rw [Window.free_law Wiener Wiener_brownian p hp]
    congr 1
    funext y
    rw [← ofReal_norm, Real.norm_of_nonneg (heatKernel_nonneg _ _)]

theorem trans_le (h : nested D E) (p : Lag) :
    (area D).trans Wiener p ≤ (area E).trans Wiener p := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [Window.trans_eval _ _ _ hs, Window.trans_eval _ _ _ hs]
  exact measure_mono (fun _ hw => ⟨hw.1,fun t => h (hw.2 t)⟩)

theorem k_meas (D : Dom) (r : ℝ) : Measurable (Function.uncurry (k D r)) := by
  unfold Function.uncurry k
  apply Measurable.ite ((measurableSet_le measurable_const measurable_fst.fst).inter
    (measurableSet_lt measurable_fst.fst measurable_snd.fst)) _ measurable_const
  exact (by fun_prop : Measurable (fun z : Pt × Pt =>
    Real.exp (-r * (z.2.1 - z.1.1)))).mul ((row_meas D).comp
      (((measurable_snd.fst.sub measurable_fst.fst).prodMk measurable_fst.snd).prodMk
        measurable_snd.snd))

theorem k_nn (D : Dom) (r : ℝ) (q p : Pt) : 0 ≤ k D r q p := by
  unfold k
  split
  · exact mul_nonneg (Real.exp_pos _).le (row_nn _ _ _)
  exact le_rfl

theorem k_space (D : Dom) (r t : ℝ) (q : Pt) :
    Integrable (fun y => k D r q (t,y)) := by
  by_cases h : 0 ≤ q.1 ∧ q.1 < t
  · simp only [k,ite_eq_left h]
    exact (row_int D (t-q.1,q.2) (sub_pos.mpr h.2)).const_mul _
  simp [k,h]

theorem k_mass (D : Dom) (hr : 0 ≤ r) (t : ℝ) (q : Pt) :
    (∫ y, k D r q (t,y)) ≤ 1 := by
  by_cases h : 0 ≤ q.1 ∧ q.1 < t
  · have hp := sub_pos.mpr h.2
    refine (integral_mono (k_space D r t q) (integrable_heatKernel_sub hp q.2) ?_).trans_eq
      (integral_heatKernel_sub hp q.2)
    intro y
    simp only [k,ite_eq_left h]
    exact (mul_le_of_le_one_left (row_nn _ _ _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr) hp.le))).trans (row_le _ _ _)
  simp [k,h]

theorem k_int (D : Dom) (hr : 0 ≤ r) (T : ℝ≥0) (q : Pt) :
    Integrable (k D r q) (strip T) := by
  have m : Measurable (k D r q) := (k_meas D r).comp measurable_prodMk_left
  refine (integrable_prod_iff m.aestronglyMeasurable).mpr
    ⟨ae_of_all _ (fun t => k_space D r t q),?_⟩
  refine (integrable_const (1:ℝ)).mono'
    (m.norm.stronglyMeasurable.integral_prod_right' (ν := volume)).aestronglyMeasurable ?_
  filter_upwards with t
  simp only [Real.norm_of_nonneg (k_nn _ _ _ _), Real.norm_of_nonneg
    (integral_nonneg (fun y => k_nn D r q (t,y)))]
  exact k_mass D hr t q

theorem test_meas (D : Dom) (r : ℝ) (hf : Measurable f) :
    Measurable (fun z : Pt × ℝ => test D r z.2 (fun y => f (z.2,y)) z.1) := by
  have h : Measurable (fun a : (Pt × ℝ) × ℝ =>
      k D r a.1.1 (a.1.2,a.2) * f (a.1.2,a.2)) :=
    ((k_meas D r).comp (measurable_fst.fst.prodMk
      (measurable_fst.snd.prodMk measurable_snd))).mul
        (hf.comp (measurable_fst.snd.prodMk measurable_snd))
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem test_law (D : Dom) (r : ℝ) (h : 0 ≤ q.1 ∧ q.1 < t) (φ : ℝ → ℝ) :
    test D r t φ q = Real.exp (-r * (t-q.1)) *
      ∫ y, φ y ∂(area D).trans Wiener (t-q.1,q.2) := by
  rw [← row_law D _ (sub_pos.mpr h.2)]
  simp only [test,k,ite_eq_left h,mul_assoc,integral_const_mul]

theorem test_zero (D : Dom) (r : ℝ) (h : ¬(0 ≤ q.1 ∧ q.1 < t)) (φ : ℝ → ℝ) :
    test D r t φ q = 0 := by simp [test,k,h]

theorem test_bound (D : Dom) (hr : 0 ≤ r) (t : ℝ) (q : Pt)
    (_hm : Measurable φ) (hb : ∀ y, ‖φ y‖ ≤ B) : ‖test D r t φ q‖ ≤ B := by
  have hn := (norm_nonneg _).trans (hb 0)
  refine (norm_integral_le_of_norm_le ((k_space D r t q).mul_const B) ?_).trans ?_
  · filter_upwards with y
    rw [norm_mul,Real.norm_of_nonneg (k_nn _ _ _ _)]
    exact mul_le_mul_of_nonneg_left (hb y) (k_nn _ _ _ _)
  rw [integral_mul_const]
  exact mul_le_of_le_one_left hn (k_mass D hr t q)

theorem test_bt (D : Dom) (hr : 0 ≤ r) (t : ℝ) (hφ : BTest φ) :
    BTest (test D r t φ) := by
  obtain ⟨hm,B,hb⟩ := hφ
  have ma : Measurable (fun z : Pt × ℝ => k D r z.1 (t,z.2) * φ z.2) :=
    ((k_meas D r).comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))).mul
      (hm.comp measurable_snd)
  exact ⟨(ma.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable,
    B,fun q => test_bound D hr t q hm hb⟩

theorem test_nn (D : Dom) (r t : ℝ) (h : ∀ y, 0 ≤ φ y) (q : Pt) :
    0 ≤ test D r t φ q :=
  integral_nonneg fun y => mul_nonneg (k_nn _ _ _ _) (h y)

theorem test_le (h : nested D E) (r t : ℝ) (hφ : BTest φ)
    (hn : ∀ y, 0 ≤ φ y) (q : Pt) :
    test D r t φ q ≤ test E r t φ q := by
  by_cases hp : 0 ≤ q.1 ∧ q.1 < t
  · rw [test_law D r hp,test_law E r hp]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    obtain ⟨hm,B,hb⟩ := hφ
    exact integral_mono_measure (trans_le h _) (ae_of_all _ hn)
      ((integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ hb))
  rw [test_zero D r hp,test_zero E r hp]

end Unified.Theory11.BandClosure.A2
end
