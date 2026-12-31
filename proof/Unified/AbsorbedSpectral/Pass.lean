import Unified.AbsorbedSpectral.Input

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped Topology NNReal ENNReal Unified.JointTransport.Rigidity
namespace Unified.AbsorbedSpectral
open JointTransport.Rigidity
open Theory06.Vague (Chart tests Code code density withinY)
open Local17 Local17.Physical
universe v
variable {Ω : ℕ → Type v} [m : ∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
variable {Q : ℕ → ProbabilityMeasure Slice} {R : ProbabilityMeasure Slice}
variable {x : ∀ n, Ω n → Slice} {Y Z : ∀ n, Ω n → FM}
variable {Φ : FM → ℝ} {γ c : ℝ} {b : ℕ → ℝ} {f : ℝ → ℝ}

theorem gap_bad_prob (a : chartData Φ) (hg : γ ∈ Ico 0 1) (hf : control f)
    (hb : Tendsto b atTop (𝓝 c)) (h : ShortLimitData P Q x Y Z Φ γ f b)
    {L ε : ℝ} (hε : 0 < ε) {H : Code → ℝ} (hH : Continuous H)
    (heq : ∀ p : Chart L, H p.val = (a L).choose p)
    {τ : ℝ≥0∞} (hτ : 0 < τ)
    (ht : ∀ᶠ n in atTop, P n (weightBad Y Z L n) ≤ τ/2) :
    ∀ᶠ n in atTop, (Q n : Measure Slice) (openBad H γ c f L ε) ≤ τ := by
  let e := ε/(4+|c|)
  have he : 0 < e := div_pos hε (by positivity)
  have hsmall : (3+|c|)*e < ε := by
    unfold e
    rw [← mul_div_assoc,div_lt_iff₀ (by positivity : 0 < 4+|c|)]
    nlinarith
  obtain ⟨J,hJ⟩ := chart_compare (L:=L) a he
  let E₁ n := ⋃ j ∈ J, testBad γ f x Y true j n
  let E₂ n := ⋃ j ∈ J, testBad γ f x Z false j n
  let E₃ := errorBad Φ Y Z b e
  have hE₁ : vanishes P E₁ := vanishes.finset J (fun j _ => h.left j)
  have hE₂ : vanishes P E₂ := vanishes.finset J (fun j _ => h.right j)
  have hE₃ : vanishes P E₃ := h.spectral e he
  have hE := ((hE₁.union hE₂).union hE₃).eventually_lt (ENNReal.half_pos hτ.ne')
  obtain ⟨C,hC,hbound⟩ := chart_abs_bound a L
  have hc : ∀ᶠ n in atTop, |b n-c| * C ≤ e := by
    have hh : Tendsto (fun n => |b n-c| * C) atTop (𝓝 0) := by
      simpa [mul_comm] using ((hb.sub_const c).abs.const_mul C)
    exact hh.eventually (ge_mem_nhds he)
  filter_upwards [ht,hE,hc] with n hweight herr hcoef
  rw [← h.law n,Measure.map_apply (h.meas n) (openBad_open hH hg hf).measurableSet]
  have hs : ∀ᵐ ω ∂P n, ω ∈ (x n ⁻¹' openBad H γ c f L ε) →
      ω ∈ weightBad Y Z L n ∪ ((E₁ n ∪ E₂ n) ∪ E₃ n) := by
    filter_upwards [h.levels n] with w hw hx
    by_contra! hnot
    simp only [mem_union,not_or] at hnot
    have hws : moment (Y n w) 128 ≤ L ∧ moment (Z n w) 128 ≤ L := by
      simpa [weightBad,not_or] using hnot.1
    have hnd : |Φ (Y n w)-b n*Φ (Z n w)| ≤ e := by
      simpa [E₃,errorBad] using hnot.2.2
    have hg1 := transform_level hg.2 hw.1 hf.1.continuous.measurable.aemeasurable (ae_of_all _ hf.2.2)
    have hg2 := transform_level hg.2 hw.2 hf.1.continuous.measurable.aemeasurable (ae_of_all _ hf.2.2)
    have hμ : withinY (Y n w : Measure ℝ) L :=
      ⟨Theory06.Vague.moment_int _ (by norm_num),hws.1⟩
    have hν : withinY (Z n w : Measure ℝ) L :=
      ⟨Theory06.Vague.moment_int _ (by norm_num),hws.2⟩
    have ht1 : withinY (density (Theory06.Vague.transform γ f (read (x n w).1.1))) L :=
      ⟨hg1.2.1,hg1.2.2.trans hx.1.le⟩
    have ht2 : withinY (density (Theory06.Vague.transform γ f (read (x n w).1.2))) L :=
      ⟨hg2.2.1,hg2.2.2.trans hx.2.1.le⟩
    have htest1 (j : ↥tests × ℕ) (hj : j ∈ J) :
        |code (Y n w : Measure ℝ) j.1-transformedCode γ f (x n w).1.1 j.1| ≤ 1/((j.2:ℝ)+1) := by
      have hh : w ∉ E₁ n := hnot.2.1.1
      by_contra! hh'
      exact hh (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hh'⟩⟩)
    have htest2 (j : ↥tests × ℕ) (hj : j ∈ J) :
        |code (Z n w : Measure ℝ) j.1-transformedCode γ f (x n w).1.2 j.1| ≤ 1/((j.2:ℝ)+1) := by
      have hh : w ∉ E₂ n := hnot.2.1.2
      by_contra! hh'
      exact hh (mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hj,hh'⟩⟩)
    have hcom1 := hJ (μ:=(Y n w : Measure ℝ)) (ν:=density (Theory06.Vague.transform γ f (read (x n w).1.1)))
      inferInstance (Theory06.Vague.density_finite hg1.1) hμ ht1 htest1
    have hcom2 := hJ (μ:=(Z n w : Measure ℝ)) (ν:=density (Theory06.Vague.transform γ f (read (x n w).1.2)))
      inferInstance (Theory06.Vague.density_finite hg2.1) hν ht2 htest2
    rw [chartValue_finite a (Y n w),abs_sub_comm] at hcom1
    rw [chartValue_finite a (Z n w),abs_sub_comm] at hcom2
    have hbc : |(b n-c)*Φ (Z n w)| ≤ e := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left (hbound _ hws.2) (abs_nonneg _)).trans hcoef
    have hh := triangle_gap (le_refl |c|) (abs_nonneg c) he.le hcom1.le hcom2.le hnd hbc
    have hh' := chartGap_eq (c:=c) a heq hg.2 hf hw hx.1.le hx.2.1.le
    exact (not_lt_of_ge ((hh'.trans_le hh).trans hsmall.le)) hx.2.2
  exact (measure_mono_ae hs).trans ((measure_union_le _ _).trans
    ((add_le_add hweight herr.le).trans (ENNReal.add_halves τ).le))

end Unified.AbsorbedSpectral
#print axioms Unified.AbsorbedSpectral.gap_bad_prob
