import Unified.Theory11.Flow
import Unified.Poisson
import Mathlib.MeasureTheory.Integral.Prod

noncomputable section
open MeasureTheory Set Unified.Stable
open scoped NNReal ENNReal
namespace Unified.Theory11

abbrev clock : Measure ℝ≥0 := (volume : Measure ℝ).comap ((↑) : ℝ≥0 → ℝ)

theorem clock_Ioc {s t : ℝ≥0} (_hst : s ≤ t) :
    clock (Ioc s t) = ENNReal.ofReal ((t : ℝ) - s) := by
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  have hi : NNReal.toReal '' Ioc s t = Ioc (s : ℝ) (t : ℝ) := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x,s.val_nonneg.trans hx.1.le⟩,hx,rfl⟩
  rw [clock, he.comap_apply, hi, Real.volume_Ioc]

instance clockSigma : SigmaFinite clock :=
  SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable

def slab (s t : ℝ≥0) (x l : ℝ) (J : Set ℝ) (p : Point) : ℝ :=
  (Ioc s t).indicator (fun _ => (1 : ℝ)) p.1 *
    ((Ico x (x+l)).indicator (fun _ => (1 : ℝ)) p.2.1 *
      J.indicator (fun z => z ^ 2) p.2.2)

def moment (α : Index) (J : Set ℝ) := ∫ z in J, z ^ 2 ∂marks α

theorem slab_integral (α : Index) {s t : ℝ≥0} (hs : s ≤ t) (x l : ℝ)
    (hl : 0 < l) {J : Set ℝ} (hJ : MeasurableSet J)
    (hi : IntegrableOn (fun z : ℝ => z ^ 2) J (marks α)) :
    Integrable (slab s t x l J) (intensity α) ∧
    (∫ p, slab s t x l J p ∂intensity α) = ((t : ℝ) - s) * (l * moment α J) := by
  have ht : Integrable ((Ioc s t).indicator (fun _ => (1 : ℝ))) clock :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by rw [clock_Ioc hs]; finiteness))
  have hx : Integrable ((Ico x (x+l)).indicator (fun _ => (1 : ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ico).mpr (integrableOn_const (by rw [Real.volume_Ico]; finiteness))
  refine ⟨ht.mul_prod (hx.mul_prod ((integrable_indicator_iff hJ).mpr hi)), ?_⟩
  unfold slab intensity
  rw [integral_prod_mul ((Ioc s t).indicator (fun _ => (1 : ℝ))) (fun q : ℝ × ℝ =>
    (Ico x (x+l)).indicator (fun _ => (1 : ℝ)) q.1 * J.indicator (fun z => z ^ 2) q.2),
    integral_prod_mul ((Ico x (x+l)).indicator (fun _ => (1 : ℝ))) (J.indicator (fun z => z ^ 2)),  integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ico, integral_indicator hJ, setIntegral_const, setIntegral_const]
  simp [Measure.real, ← show clock = (volume : Measure ℝ).comap NNReal.toReal from rfl,
    clock_Ioc hs, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr (show (s:ℝ) ≤ t from hs)),
    ENNReal.toReal_ofReal hl.le, moment]

variable {D : Finset ℤ}

def cell (P : Model D) (i : ↥D) := (i.val : ℝ) * P.l

def noise (P : Model D) (s t : ℝ≥0) (ε M : ℝ) (i : ↥D)
    (v : Point → ℝ) (p : Point) : ℝ :=
  if p.1 ∈ Ioc s t ∧ p.2.1 ∈ Ico (cell P i) (cell P i + P.l) ∧ p.2.2 ∈ Ioc ε M then
    P.e i * P.b (v p) * p.2.2 / P.l else 0

lemma scaled_square (P : Model D) (i : ↥D) {B : ℝ≥0} (hb : LipschitzWith B P.b)
    (u v z R : ℝ) (h : (u - v)^2 ≤ R) :
    (P.e i * P.b u * z / P.l - P.e i * P.b v * z / P.l)^2 ≤
      ((B : ℝ)^2 / P.l^2) * R * z^2 := by
  have hr := (sq_nonneg _).trans h
  have hd := hb.dist_le_mul u v
  rw [Real.dist_eq, Real.dist_eq] at hd
  have hk := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs, mul_pow, sq_abs] at hk
  have hu := hk.trans (mul_le_mul_of_nonneg_left h (sq_nonneg _))
  rcases P.binary i with he | he
  · simp only [he,zero_mul,zero_div,sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity
  · rw [he,one_mul,one_mul,← sub_div,← sub_mul,div_pow,mul_pow]
    calc
      _ ≤ ((B : ℝ)^2 * R) * z^2 / P.l^2 :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hu (sq_nonneg _)) (sq_nonneg _)
      _ = _ := by ring

lemma noise_square (P : Model D) {s t : ℝ≥0} {δ ε M : ℝ}
    (hd : 0 ≤ δ) (he : δ ≤ ε) (_hM : ε < M) (i : ↥D) {B : ℝ≥0}
    (hb : LipschitzWith B P.b) (v w : Point → ℝ) (p : Point) {R S : ℝ}
    (hr : 0 ≤ R) (hs : 0 ≤ S)
    (hdiff : p.1 ∈ Ioc s t → (v p - w p)^2 ≤ R)
    (hsize : p.1 ∈ Ioc s t → (v p)^2 ≤ S) :
    (noise P s t δ M i v p - noise P s t ε M i w p)^2 ≤
      ((B : ℝ)^2 / P.l^2 * R) * slab s t (cell P i) P.l (Ioc 0 M) p +
      ((B : ℝ)^2 / P.l^2 * S) * slab s t (cell P i) P.l (Ioc 0 ε) p := by
  by_cases ht : p.1 ∈ Ioc s t
  · by_cases hx : p.2.1 ∈ Ico (cell P i) (cell P i + P.l)
    · simp only [noise, slab, ht, hx, indicator_of_mem, one_mul, true_and]
      have hn (J : Set ℝ) : 0 ≤ J.indicator (fun z => z^2) p.2.2 :=
        indicator_nonneg (fun _ _ => sq_nonneg _) _
      have hn1 := mul_nonneg (show 0 ≤ (B:ℝ)^2 / P.l^2 * R by positivity)
        (hn (Ioc 0 M))
      have hn2 := mul_nonneg (show 0 ≤ (B:ℝ)^2 / P.l^2 * S by positivity)
        (hn (Ioc 0 ε))
      by_cases hz : p.2.2 ∈ Ioc ε M
      · have hδ : p.2.2 ∈ Ioc δ M := ⟨he.trans_lt hz.1,hz.2⟩
        have hj : p.2.2 ∈ Ioc 0 M := ⟨hd.trans_lt hδ.1, hz.2⟩
        rw [ite_eq_left hz,ite_eq_left hδ,indicator_of_mem hj]
        exact (scaled_square P i hb _ _ _ _ (hdiff ht)).trans (le_add_of_nonneg_right hn2)
      rw [ite_eq_right hz, sub_zero]
      by_cases hδ : p.2.2 ∈ Ioc δ M
      · have he' : p.2.2 ≤ ε := le_of_not_gt (fun h => hz ⟨h,hδ.2⟩)
        have hj : p.2.2 ∈ Ioc 0 ε := ⟨hd.trans_lt hδ.1,he'⟩
        rw [ite_eq_left hδ, indicator_of_mem hj]
        have h := scaled_square P i hb (v p) 0 p.2.2 S (by simpa using hsize ht)
        simp only [P.zero, mul_zero, zero_mul, zero_div, sub_zero] at h
        exact h.trans (le_add_of_nonneg_left hn1)
      · rw [ite_eq_right hδ, zero_pow (by decide : 2 ≠ 0)]
        exact add_nonneg hn1 hn2
    · simp [noise,slab,hx]
  · simp [noise,slab,ht]

end Unified.Theory11
