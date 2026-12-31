import Unified.TailInterface

/-! Good-lambda estimate for the normalized local Walsh integral.
We stop finite orthogonal projections, then transfer the strict upper
tail by Parseval. The lower threshold is kept non-strict throughout. -/

open MeasureTheory Set Filter TopologicalSpace SheTheorem Unified.Tail
open scoped NNReal ENNReal InnerProductSpace
noncomputable section

namespace SHEUnified.R3B

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P]

/-- The local isometry for a bounded stochastic interval is used through
stopped_energy_le. No square moment of the full clock is required. -/
theorem finite_good_lambda {κ : Type*} [Fintype κ]
    {K : ℝ≥0 → Ω → ℝ → EuclideanSpace ℝ κ} (W : WhiteNoise P F)
    (hp : ∀ i, PredictableField F (coord K i))
    (hloc : ∀ i, LocallySquareIntegrable P (coord K i))
    (T : ℝ≥0) {l δ : ℝ} (hl : 0 < l) (hd : 0 < δ) :
    P {ω | ENNReal.ofReal (2*l) < peak (size (Z W hp hloc)) T ω} ≤
      P {ω | ENNReal.ofReal (δ*l) < energy K T ω ^ ((1:ℝ)/2)} +
      ENNReal.ofReal (4*δ^2) * P {ω | ENNReal.ofReal l ≤ peak (size (Z W hp hloc)) T ω} := by
  let M := Z W hp hloc
  have hs : SquareBound P F M (energy K) :=
    fun hu hv huv t ht => stopped_energy_le W hp hloc hu hv huv t ht
  let L := ENNReal.ofReal l
  let d := ENNReal.ofReal (δ*l) ^ 2
  let Y := fun ω => energy K T ω ^ ((1:ℝ)/2)
  have hL : ENNReal.ofReal (2*l) = 2*L := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  rw [hL]
  let S := {ω | 2*L < peak (size M) T ω ∧ energy K T ω ≤ d}
  refine (measure_mono (show {ω | 2*L < peak (size M) T ω} ⊆
    {ω | ENNReal.ofReal (δ*l) < Y ω} ∪ S from ?_)).trans
      ((measure_union_le ..).trans (add_le_add le_rfl ?_))
  · intro ω hw
    by_cases h : ENNReal.ofReal (δ*l) < Y ω
    · exact .inl h
    refine .inr ⟨hw,?_⟩
    have hu := pow_le_pow_left₀ (show 0 ≤ Y ω from bot_le) (le_of_not_gt h) 2
    rw [show Y ω ^ 2 = energy K T ω by
      rw [← ENNReal.rpow_two]; unfold Y; rw [← ENNReal.rpow_mul]; norm_num] at hu
    exact hu
  · apply (ENNReal.mul_le_mul_iff_right (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hl).ne')
      (ENNReal.pow_ne_top (n:=2) ENNReal.ofReal_ne_top)).mp
    refine (large_small hs (Z_continuous W hp hloc) (Z_zero W hp hloc)
      (size_adapted (Z_adapted W hp hloc)) (energy_adapted hp) (energy_mono K)
      (energy_cap K) T L d).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    apply mul_le_mul_left
    unfold d
    rw [ENNReal.ofReal_mul hd.le, mul_pow, ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
      ENNReal.ofReal_pow hd.le, ENNReal.ofReal_ofNat]
    calc
      _ ≤ 4 * (ENNReal.ofReal δ ^ 2 * ENNReal.ofReal l ^ 2) := mul_le_mul_left (by norm_num) _
      _ = _ := by ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {ι : Type*} [Countable ι] {b : HilbertBasis ι ℝ E}
    {H : ℝ≥0 → Ω → ℝ → E} {T : ℝ≥0} {M : ℝ≥0 → Ω → E}
    {W : WhiteNoise P F} {h : Pred F H} {hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞}

/-- The same full-measure set works for all observation times. -/
theorem projection_peak_le (j : Walsh W b h hf M) (u : Finset ι) :
    ∀ᵐ ω ∂P, peak (size (rectangle u (gaussCoord W b h hf))) T ω ≤ peak (size M) T ω := by
  filter_upwards [j.2.2] with ω hω
  refine iSup_mono fun t => iSup_mono fun _ => ?_
  unfold size
  rw [← ofReal_norm, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [rectangle_sq]
  simpa only [hω] using bessel b u (M t ω)

/-- The v8 inequality for every continuous local integral with the prescribed
Walsh coordinates. Only the energy on (0,T] is assumed finite almost surely. -/
theorem gaussian_clock_good_lambda (j : Walsh W b h hf M)
    (l δ : ℝ) (hl : 0 < l) (hd : 0 < δ) :
    P {ω | ENNReal.ofReal (2*l) < peak (size M) T ω} ≤
      P {ω | ENNReal.ofReal (δ*l) < clock 2 0 T H ω ^ ((1:ℝ)/2)} +
      ENNReal.ofReal (4*δ^2) * P {ω | ENNReal.ofReal l ≤ peak (size M) T ω} := by
  have h2 : 0 < 2*l := by positivity
  rw [← univ_inter {ω | ENNReal.ofReal (2*l) < peak (size M) T ω}]
  apply transfer_prob b j.2.2 h2
  intro u
  let c := gaussCoord W b h hf
  have hp := window_pred (project_coordinates b h u) 0 T
  have hlc := window_local (project_coordinates b h u) (project_window_finite b hf u)
  have hfin := finite_good_lambda W hp hlc T hl hd
  rw [← gaussCoord_rectangle W b h hf u] at hfin
  refine (measure_mono ?_).trans (hfin.trans (add_le_add (measure_mono ?_)
    (mul_le_mul_of_nonneg_left (measure_mono_ae ?_) zero_le)))
  · rintro ω ⟨_,t,ht,ht'⟩
    have hn : 2*l < ‖rectangle u c t ω‖ := by
      apply lt_of_not_ge
      intro hle
      exact ht'.not_ge ((rectangle_sq u c t ω).symm.le.trans
        (pow_le_pow_left₀ (norm_nonneg _) hle 2))
    exact lt_of_lt_of_le (show ENNReal.ofReal (2*l) < size (rectangle u c) t ω from by
      rw [size, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg h2.le).mpr hn)
      (le_iSup₂_of_le t ht le_rfl)
  · intro ω hω
    change ENNReal.ofReal (δ*l) < energy (window 0 T (project b u H)) T ω ^ ((1:ℝ)/2) at hω
    change ENNReal.ofReal (δ*l) < clock 2 0 T H ω ^ ((1:ℝ)/2)
    apply lt_of_lt_of_le hω
    refine ENNReal.rpow_le_rpow ?_ (by norm_num)
    rw [energy_window, ← clock_two]
    exact clock_mono (by norm_num) (project_le b u) 0 T ω
  · filter_upwards [projection_peak_le j u] with ω hω he
    exact le_trans he hω

/-- Direct application to the constructed integral, with no hypothesis on M. -/
theorem walshMap_good_lambda (b : HilbertBasis ι ℝ E) (W : WhiteNoise P F)
    (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (l δ : ℝ) (hl : 0 < l) (hd : 0 < δ) :
    P {ω | ENNReal.ofReal (2*l) < peak (size (walshMap b W T H)) T ω} ≤
      P {ω | ENNReal.ofReal (δ*l) < clock 2 0 T H ω ^ ((1:ℝ)/2)} +
      ENNReal.ofReal (4*δ^2) * P {ω | ENNReal.ofReal l ≤ peak (size (walshMap b W T H)) T ω} :=
  gaussian_clock_good_lambda (walshMap_spec b W h hf) l δ hl hd

/-- A version specified at deterministic times up to T suffices. Continuity
is needed only almost surely, on the time interval being tested. -/
theorem continuous_version_good_lambda (b : HilbertBasis ι ℝ E) (W : WhiteNoise P F)
    (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞)
    (hc : ∀ᵐ ω ∂P, Continuous (fun t => M (min t T) ω))
    (he : ∀ i t, t ≤ T → ∀ᵐ ω ∂P, ⟪b i, M t ω⟫_ℝ = gaussCoord W b h hf i t ω)
    (l δ : ℝ) (hl : 0 < l) (hd : 0 < δ) :
    P {ω | ENNReal.ofReal (2*l) < peak (size M) T ω} ≤
      P {ω | ENNReal.ofReal (δ*l) < clock 2 0 T H ω ^ ((1:ℝ)/2)} +
      ENNReal.ofReal (4*δ^2) * P {ω | ENNReal.ofReal l ≤ peak (size M) T ω} := by
  let N := walshMap b W T H
  have j : Walsh W b h hf N := walshMap_spec b W h hf
  have ht (t : ℝ≥0) : ∀ᵐ ω ∂P, M (min t T) ω = N (min t T) ω := by
    filter_upwards [ae_all_iff.mpr fun i => he i _ (min_le_right t T), j.2.2] with ω hu hv
    apply b.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.repr_apply_apply, hu i, hv]
  have heq : peak (size M) T =ᵐ[P] peak (size N) T := by
    filter_upwards [hc, ae_all_iff.mpr fun n => ht (denseSeq ℝ≥0 n)] with ω hω hq
    have hall := (denseRange_denseSeq ℝ≥0).equalizer hω
      ((j.2.1 ω).comp (continuous_id.min (continuous_const (y:=T)))) (funext hq)
    refine iSup_congr fun t => iSup_congr fun ht' => ?_
    have hv : M t ω = N t ω := by
      simpa only [Function.comp_apply, id_eq, min_eq_left ht'] using congrFun hall t
    rw [size, size, hv]
  refine (measure_mono_ae ?_).trans ((walshMap_good_lambda b W h hf l δ hl hd).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (measure_mono_ae ?_) zero_le)))
  · filter_upwards [heq] with ω hw hx
    exact lt_of_lt_of_eq hx hw
  · filter_upwards [heq] with ω hw hx
    exact le_trans hx hw.ge

/-- No external basis, integral, stopping estimate or moment bound is
needed as data. The same continuous local integral works for all levels. -/
theorem exists_walsh_good_lambda (W : WhiteNoise P F)
    (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 0 T H ω ≠ ∞) :
    ∃ M : ℝ≥0 → Ω → E,
      (∃ s : Set E, s.Countable ∧ ∃ b : HilbertBasis s ℝ E, Walsh W b h hf M) ∧
      ∀ l δ : ℝ, 0 < l → 0 < δ →
        P {ω | ENNReal.ofReal (2*l) < peak (size M) T ω} ≤
          P {ω | ENNReal.ofReal (δ*l) < clock 2 0 T H ω ^ ((1:ℝ)/2)} +
          ENNReal.ofReal (4*δ^2) * P {ω | ENNReal.ofReal l ≤ peak (size M) T ω} := by
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  exact ⟨walshMap b W T H, ⟨s,hs,b,walshMap_spec b W h hf⟩, walshMap_good_lambda b W h hf⟩

end SHEUnified.R3B
