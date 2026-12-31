import Unified.Local16.HilbertRaw
import Unified.BridgeMax

/-! Hilbert-valued weak L² maximal inequality, reducing via conditional
Jensen to SheTheorem's countable-grid estimate as in BridgeMax. -/
open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {Q : Measure Ω} [IsProbabilityMeasure Q] {E : Type*} [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [CompleteSpace E]

theorem hilbert_doob {J : ℝ≥0 → Ω → E} {T : ℝ≥0}
    (hm : Martingale (fun t => J (min t T)) F Q)
    (hc : ∀ᵐ ω ∂Q, IsCadlag (fun t => J t ω))
    (hi : Integrable (fun ω => ‖J T ω‖^2) Q) {ε : ℝ} (hε : 0 < ε) :
    Q {ω | ∃ t ≤ T, ε < ‖J t ω‖} ≤
      ENNReal.ofReal (∫ ω, ‖J T ω‖^2 ∂Q) / ENNReal.ofReal ε ^ 2 := by
  let q := fun n => min (denseSeq ℝ≥0 n) T
  let u := fun ω => ‖J T ω‖^2
  have hj (n : ℕ) : ∀ᵐ ω ∂Q, ‖J (q n) ω‖^2 ≤ Q[u | F (q n)] ω := by
    have h := Integrable.norm_condExp_rpow_le (f := J T) (m := F (q n)) (μ := Q) (p := 2)
      (by norm_num) (by simpa [Real.rpow_two] using hi)
    simp only [Real.rpow_two] at h
    have he := hm.condExp_ae_eq (show q n ≤ T from min_le_right ..)
    simp only [min_self,min_eq_left (show q n ≤ T from min_le_right ..)] at he
    filter_upwards [h,he] with ω hw hw'
    rwa [← hw']
  let b : ℝ≥0 := ⟨ε^2,sq_nonneg ε⟩
  have hb := SheTheorem.doob_condExp_countableGrid (P := Q) (F := F) u hi q T
    (fun _ => min_le_right ..) b
  simp only [u,(show ∀ x : ℝ, |x^2| = x^2 from fun x => abs_of_nonneg (sq_nonneg x))] at hb
  rw [← ENNReal.ofReal_pow hε.le,show ENNReal.ofReal (ε^2) = b from @ENNReal.ofReal_coe_nnreal b,
    ENNReal.le_div_iff_mul_le
      (.inl (ENNReal.coe_ne_zero.mpr (show b ≠ 0 from ne_of_gt (by exact pow_pos hε 2))))
      (.inl ENNReal.coe_ne_top),mul_comm]
  refine le_trans (mul_le_mul_of_nonneg_left (measure_mono_ae ?_) zero_le) hb
  filter_upwards [hc,ae_all_iff.mpr hj] with ω hw hh
  rintro ⟨t,ht,hgt⟩
  have hx : ∀ᶠ r in 𝓝[>] t, ε < ‖J r ω‖ :=
    ((hw.isRightContinuous t).norm).eventually (lt_mem_nhds hgt)
  obtain ⟨r,hr,hr'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hx
  obtain ⟨_,⟨n,rfl⟩,hn,hn'⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < r from hr)
  have he : ε < ‖J (q n) ω‖ := by
    rcases ht.eq_or_lt with e|e
    · rw [show q n = t from (min_eq_right (e ▸ hn.le : T ≤ denseSeq ℝ≥0 n)).trans e.symm]
      exact hgt
    · exact hr' ⟨lt_min hn e,(min_le_left _ _).trans_lt hn'⟩
  exact ⟨n,(pow_le_pow_left₀ hε.le he.le 2).trans ((hh n).trans (le_abs_self _))⟩

end Unified.Local16
