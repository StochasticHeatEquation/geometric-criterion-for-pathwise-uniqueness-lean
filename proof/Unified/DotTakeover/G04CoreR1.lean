import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
noncomputable section

namespace G04.Dual.Recovery.Core

/-- Change variables in the restriction of a homogeneous density.
Used below with the exact stable coefficient and Real.map_volume_mul_left. -/
theorem dilate (μ : Measure ℝ) (d j : ℝ) {x : ℝ} (hx : 0 < x)
    (hmul : Measure.map (fun z => x*z) μ = ENNReal.ofReal |x⁻¹| • μ)
    {A : Set ℝ} (hA : MeasurableSet A) :
    let f := fun z : ℝ => ENNReal.ofReal (d * z ^ (-1-j))
    (∫⁻ z in ((fun t => x*t) ⁻¹' A) ∩ Ioi 0, f z ∂μ) =
      ENNReal.ofReal (x ^ j) * ∫⁻ z in A ∩ Ioi 0, f z ∂μ := by
  let f := fun z : ℝ => ENNReal.ofReal (d * z ^ (-1-j))
  let C := A ∩ Ioi 0
  let S := ((fun z => x * z) ⁻¹' A) ∩ Ioi 0
  have hm := measurable_const_mul x
  have hC : MeasurableSet C := hA.inter measurableSet_Ioi
  have hS : MeasurableSet S := (hm hA).inter measurableSet_Ioi
  have hfg : Measurable (C.indicator f) :=
    (measurable_const.mul (measurable_id.pow_const (-1-j))).ennreal_ofReal.indicator hC
  have sc (z : ℝ) :
      S.indicator f z = ENNReal.ofReal (x ^ (1+j)) * C.indicator f (x*z) := by
    by_cases hz : z ∈ S
    · have h0 : 0 < z := hz.2
      have h1 : x*z ∈ C := ⟨hz.1,mul_pos hx h0⟩
      rw [indicator_of_mem hz,indicator_of_mem h1]
      unfold f
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _)]
      congr 1
      rw [Real.mul_rpow hx.le h0.le]
      calc
        _ = (x ^ (1+j) * x ^ (-1-j)) * (d * z ^ (-1-j)) := by
          rw [← Real.rpow_add hx,show (1+j)+(-1-j) = 0 by ring,Real.rpow_zero,one_mul]
        _ = _ := by ring
    · have hn : x*z ∉ C := by
        intro h
        exact hz ⟨h.1,pos_of_mul_pos_right h.2 hx.le⟩
      rw [indicator_of_notMem hz,indicator_of_notMem hn,mul_zero]
  change (∫⁻ z in S, f z ∂μ) = ENNReal.ofReal (x ^ j) * ∫⁻ z in C, f z ∂μ
  rw [← lintegral_indicator hS,← lintegral_indicator hC]
  simp_rw [sc]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,← lintegral_map hfg hm,
    hmul,abs_of_pos (inv_pos.mpr hx),lintegral_smul_measure,
    smul_eq_mul,← mul_assoc,← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _),
    Real.rpow_add hx,Real.rpow_one,show x * x ^ j * x⁻¹ = x ^ j by
      rw [mul_comm x, mul_assoc, mul_inv_cancel₀ hx.ne',mul_one]]

/-- Pass the finite-window counting identity to increasing sections. -/
theorem sections {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (P : Measure Ω) (N : Ω → Measure X) (ν : Measure (Ω × X))
    {E : Set (Ω × X)} {U : ℕ → Set (Ω × X)} (mono : Monotone U) (cov : (⋃ n, U n) = E)
    (hm : ∀ n, AEMeasurable (fun ω => N ω (Prod.mk ω ⁻¹' U n)) P)
    (mean : ∀ n, (∫⁻ ω, N ω (Prod.mk ω ⁻¹' U n) ∂P) = ν (U n)) :
    AEMeasurable (fun ω => N ω (Prod.mk ω ⁻¹' E)) P ∧
    (∫⁻ ω, N ω (Prod.mk ω ⁻¹' E) ∂P) = ν E := by
  let Y := fun (n : ℕ) (ω : Ω) => N ω (Prod.mk ω ⁻¹' U n)
  have inc (ω : Ω) : Monotone (fun n => Y n ω) :=
    fun _ _ hn => measure_mono (preimage_mono (mono hn))
  have eq (ω : Ω) : N ω (Prod.mk ω ⁻¹' E) = ⨆ n, Y n ω := by
    have hs : Monotone (fun n => Prod.mk ω ⁻¹' U n) :=
      fun _ _ hn => preimage_mono (mono hn)
    have he := hs.measure_iUnion (μ := N ω)
    rw [← preimage_iUnion,cov] at he
    exact he
  refine ⟨aemeasurable_of_tendsto_metrizable_ae atTop hm (ae_of_all _ fun ω => ?_), ?_⟩
  · rw [eq]
    exact tendsto_atTop_iSup (inc ω)
  · rw [lintegral_congr eq, lintegral_iSup' (f:=Y) hm (ae_of_all _ inc)]
    have he := mono.measure_iUnion (μ := ν)
    rw [cov] at he
    exact (iSup_congr mean).trans he.symm

/-- First physical time in an ordered source list with the empty case at infinity. -/
def nextTime : List (ℝ≥0 × ℝ × ℝ) → WithTop ℝ≥0
  | [] => ⊤
  | p :: _ => ↑p.1

theorem nextTime_iff {l : List (ℝ≥0 × ℝ × ℝ)}
    (ho : l.Pairwise (fun p q => p.1 < q.1)) (t : ℝ≥0) :
    nextTime l ≤ t ↔ ∃ p ∈ l, p.1 ≤ t := by
  cases l with
  | nil => exact iff_of_false (WithTop.coe_lt_top t).not_ge (by simp)
  | cons p l =>
    have hh := (List.pairwise_cons.mp ho).1
    constructor
    · intro h
      exact ⟨p,List.mem_cons_self,WithTop.coe_le_coe.mp h⟩
    · rintro ⟨q,hq,ht⟩
      rcases List.mem_cons.mp hq with rfl | hq
      · exact WithTop.coe_le_coe.mpr ht
      · exact WithTop.coe_le_coe.mpr ((hh _ hq).le.trans ht)

theorem shifted_power (j α : ℝ) (hj : 0 < j) (ha : 0 < α) (r : ℝ≥0) :
    ENNReal.ofReal (((r:ℝ) ^ (α/j)) ^ j) = (r : ℝ≥0∞) ^ α := by
  rw [← Real.rpow_mul (NNReal.coe_nonneg r),div_mul_cancel₀ _ hj.ne',
    ← ENNReal.ofReal_rpow_of_nonneg (NNReal.coe_nonneg r) ha.le, ENNReal.ofReal_coe_nnreal]

theorem closed_interval (T t : ℝ≥0) (s : WithTop ℝ≥0)
    (u : ℝ≥0) (e : (u : WithTop ℝ≥0) = min (↑T) s) :
    t ∈ Ioc 0 u ↔ (0 < t ∧ (t : WithTop ℝ≥0) ≤ s) ∧ t ≤ T := by
  have hx : t ≤ u ↔ t ≤ T ∧ (t : WithTop ℝ≥0) ≤ s := by
    rw [← WithTop.coe_le_coe, e, le_min_iff, WithTop.coe_le_coe]
  simp only [mem_Ioc,hx]
  tauto

end G04.Dual.Recovery.Core
