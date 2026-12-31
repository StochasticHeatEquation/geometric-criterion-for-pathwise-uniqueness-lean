import RectangleUniform
import R5Control
import R5Start
open MeasureTheory SheTheorem Unified Group01.SuccessWeights
open scoped NNReal ENNReal
noncomputable section
namespace RectangleScreen
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {U : Paths.Process Ω} {b r k K L θ : ℝ} {N : ℕ}

open Finset
universe v
set_option maxHeartbeats 900000
theorem uniform_all {β c₀ k : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hr : 0 < r) (hr' : r < 1) (ha : 2*(k+1/2) < β) (hp : 0 < β) (hβ : β < 3-2*r)
    (hc : 0 < c₀) (C₀ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let h := b^N
    ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) (U : ℝ≥0 → Ω → FiniteMeasure ℝ) (KL : Set (Measure ℝ))
      (A : Label h → ℕ → Set Ω),
      (∀ j, ∀ i ≤ N, MeasurableSet[F (clock b (t j) i)] (A j i)) →
      (∀ j, ∀ i < N, ∀ᵐ z ∂P.restrict (prefixEvent (A j) i),
          b^r ≤ prob P F b (t j) (A j) i z) →
      (∀ j, c₀ ≤ P.real (A j 0)) →
      (∀ j z, z ∈ prefixEvent (A j) N →
        let V := U (t j - h.toNNReal) z
        zoom h k (x j) V ∈ KL ∧ ∀ i ≤ N,
          (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C₀) →
      ∃ w : Label h → Ω → ℝ, (∀ i, Measurable[F (t i-h.toNNReal)] (w i)) ∧
        (∀ i z, 0 ≤ w i z ∧ w i z ≤ h^(k+1/2)) ∧
        c ≤ (∫ z, ∑ i, w i z ∂P) ∧
        (∀ z e R, √h ≤ R → R ≤ 2 →
          ∑ i ∈ univ.filter (fun i => d t x e i ≤ R), w i z ≤ C*R^β) ∧
        ∀ j z, 0 < w j z →
          let V := U (t j - h.toNNReal) z
          zoom h k (x j) V ∈ KL ∧ ∀ i ≤ N,
            (b^i)^(-k) * Localized.heat V (127*b^i+h) (x j) ≤ C := by
  obtain ⟨p,q,hp₀,hp₁,hq₀,hq₁,eq⟩ := exponents hr hr' hp hβ
  let K := columnC b r p q
  have hk : 0 < K := by
    unfold K columnC rowC
    have := coef_pos b r
    have := sub_pos.mpr hq₁
    have := sub_pos.mpr hp₁
    positivity
  refine ⟨c₀/8/2,max ((2:ℝ)^β*(2*K)) C₀,by positivity,lt_max_of_lt_left (by positivity),?_⟩
  intro N hn
  intro h Ω m P ip F U KL A hA hl h0 hgood
  have hh : 0 < h := pow_pos hb N
  have hu : h ≤ 1 := pow_le_one₀ hb.le hb'.le
  have hm : c₀/8 ≤ ∑ i : Label h, P.real (A i 0) * h^((3:ℝ)/2) := by
    refine le_trans (b:=∑ _i : Label h, c₀ * h^((3:ℝ)/2)) ?_
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (h0 i) (by positivity))
    rw [sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul]
    nlinarith [mul_le_mul_of_nonneg_left (sizes hh hu).2.2 hc.le]
  have up (i : Label h) : (t i:ℝ) ≤ 2 := by linarith [(coordinates hh i).2.1]
  obtain ⟨w,wm,wb,ws,we,wr⟩ := weights (P:=P) F univ (@t h) x (fun i => lowT hh i.val)
    up hb hb' hr hn ha hβ hp.le hk A hA hl hm (by
      rw [eq]
      exact fun j _ => column hh hu b hp₀ hp₁ hq₀ hq₁ hr j)
  refine ⟨w,wm,wb,we,?_,?_⟩
  · intro z e R hr' hR
    have hr0 := (Real.sqrt_nonneg _).trans hr'
    exact (wr z e R hr' hR).trans (mul_le_mul_of_nonneg_right
      (le_max_left ..) (Real.rpow_nonneg hr0 _))
  · intro j z hpos
    obtain ⟨a',b'⟩ := hgood j z (ws j z hpos)
    exact ⟨a',fun i hi => (b' i hi).trans (le_max_right ..)⟩

#check coordinates
#print prob
#print hit
#check ae_restrict_of_ae_restrict_of_subset
#check Real.rpow_mul_natCast
#check condExp_mono
#check SHEClosed.Conditional.Scheme.regularized
#print axioms uniform_all
end RectangleScreen
