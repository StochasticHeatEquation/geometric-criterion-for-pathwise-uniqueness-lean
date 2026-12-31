import RectangleColumn
import LocalizedCover
open MeasureTheory Finset Group01.SuccessWeights
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {ι : Type*} [DecidableEq ι] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b r a : ℝ} {N : ℕ}

def zoom (h k x : ℝ) (U : FiniteMeasure ℝ) : Measure ℝ :=
  ENNReal.ofReal (h^(-k-1/2)) • (U : Measure ℝ).map (fun y => (y-x)/√h)

theorem zoom_apply {h : ℝ} (hh : 0 < h) (k x : ℝ) (U : FiniteMeasure ℝ)
    {B : Set ℝ} (hB : MeasurableSet B) :
    zoom h k x U B = ENNReal.ofReal (h^(-k-1/2)) *
      (U : Measure ℝ) ((fun y => x+√h*y) '' B) := by
  rw [zoom,Measure.smul_apply,Measure.map_apply (by fun_prop) hB,smul_eq_mul]
  congr 2
  ext y
  constructor
  · intro hy
    exact ⟨(y-x)/√h,hy,by dsimp; rw [mul_div_cancel₀ _ (by positivity)]; ring⟩
  · rintro ⟨z,hz,rfl⟩
    change (x + √h*z-x)/√h ∈ B
    rwa [add_sub_cancel_left,mul_div_cancel_left₀ _ (by positivity)]

set_option maxHeartbeats 900000
theorem uniform {β c₀ k : ℝ} (hb : 0 < b) (hb' : b < 1)
    (hr : 0 < r) (hr' : r < 1) (ha : 2*(k+1/2) < β) (hp : 0 < β) (hβ : β < 3-2*r)
    (hc : 0 < c₀) (C₀ : ℝ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
    let h := b^N
    ∀ (F : Filtration ℝ≥0 m) (U : ℝ≥0 → Ω → FiniteMeasure ℝ) (KL : Set (Measure ℝ))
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
  intro h F U KL A hA hl h0 hgood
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

#print axioms zoom_apply
#print axioms uniform
end RectangleScreen
