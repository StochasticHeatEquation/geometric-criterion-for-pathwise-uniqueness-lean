import Unified.TailGood
import Unified.TailReconstruct
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {E : Type*} [NormedAddCommGroup E] {ι : Type*}

def rectangle (u : Finset ι) (c : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    EuclideanSpace ℝ u := WithLp.toLp 2 fun i => c i.val t ω


omit m in
theorem detect_right {X : ℝ≥0 → Ω → ℝ≥0∞}
    (hr : ∀ ω, IsRightContinuous (fun t => X t ω)) : Detect X := by
  rintro ω s b ⟨u,hu,hb⟩
  have he : ∀ᶠ t in 𝓝[>] u, t < s ∧ b < X t ω :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds hu)).and
      ((hr ω u).eventually (lt_mem_nhds hb))
  obtain ⟨v,hv,hh⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo (nonempty_Ioo.mpr hv)
  exact ⟨i,hh hi⟩

theorem peak_meas_cadlag [MeasurableSpace E] [BorelSpace E] {M : ℝ≥0 → Ω → E}
    (ha : Adapted F M) (hc : ∀ ω, IsCadlag (fun t => M t ω)) (T : ℝ≥0) :
    Measurable (peak (size M) T) :=
  peak_meas (F := F) (fun t => by let _ : MeasurableSpace Ω := F t; exact (ha t).eNorm)
    (detect_right fun ω t => ((hc ω).isRightContinuous t).eNorm) T

omit m in
theorem rectangle_sq (u : Finset ι) (c : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    ‖rectangle u c t ω‖^2 = ∑ i ∈ u, (c i t ω)^2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [rectangle,WithLp.ofLp_toLp,Real.norm_eq_abs,sq_abs]
  exact u.sum_attach (fun i => (c i t ω)^2)

variable {c : ι → ℝ≥0 → Ω → ℝ}

theorem rectangle_peak_meas (had : ∀ i, Adapted F (c i))
    (hc : ∀ i ω, IsCadlag (fun t => c i t ω)) (u : Finset ι) (T : ℝ≥0) :
    Measurable (peak (size (rectangle u c)) T) := by
  refine peak_meas (F := F) (fun t => ?_) (detect_right fun ω t => ?_) T
  · let : MeasurableSpace Ω := F t
    exact ((PiLp.continuous_toLp 2 (fun _ : u => ℝ)).measurable.comp
      (Measurable.of_eval (fun i : u => had i.val t))).eNorm
  · exact ((PiLp.continuous_toLp 2 (fun _ : u => ℝ)).continuousAt.tendsto.comp
      (tendsto_pi_nhds.mpr (fun i : u => (hc i.val ω).isRightContinuous t))).eNorm


omit m in
private theorem sum_mono (c : ι → ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    Monotone (fun u : Finset ι => ∑ i ∈ u, (c i t ω)^2) :=
  fun _ _ h => Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

omit m in
theorem rectangle_mono (c : ι → ℝ≥0 → Ω → ℝ) (T : ℝ≥0) :
    Monotone (fun u : Finset ι => peak (size (rectangle u c)) T) := by
  intro u v huv ω
  refine iSup_mono fun t => iSup_mono fun _ => ?_
  unfold size
  rw [← ofReal_norm,← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [rectangle_sq,rectangle_sq]
  exact sum_mono c t ω huv

variable [InnerProductSpace ℝ E] {M : ℝ≥0 → Ω → E}
    {T : ℝ≥0} {G : Set Ω} {B : ℝ≥0∞} {q ℓ : ℝ}

omit m in
private theorem sq_limit (b : HilbertBasis ι ℝ E) {ω : Ω}
    (he : ∀ i t, inner ℝ (b i) (M t ω) = c i t ω) (t : ℝ≥0) :
    Tendsto (fun u : Finset ι => ∑ i ∈ u, (c i t ω)^2) atTop (𝓝 (‖M t ω‖^2)) := by
  have hp := b.hasSum_norm_inner_sq (M t ω)
  simp only [he,Real.norm_eq_abs,sq_abs] at hp
  exact hp

omit m in
private theorem peak_le (b : HilbertBasis ι ℝ E) {ω : Ω}
    (he : ∀ i t, inner ℝ (b i) (M t ω) = c i t ω) (T : ℝ≥0) :
    peak (size M) T ω ≤ ⨆ u : Finset ι, peak (size (rectangle u c)) T ω := by
  refine iSup₂_le fun t ht => ?_
  have he' := ENNReal.tendsto_ofReal (sq_limit b he t).sqrt
  rw [Real.sqrt_sq (norm_nonneg _),ofReal_norm] at he'
  apply le_of_tendsto he'
  filter_upwards with u
  rw [← rectangle_sq u c t ω,Real.sqrt_sq (norm_nonneg _),ofReal_norm]
  exact le_iSup_of_le u (le_iSup₂_of_le t ht le_rfl)

variable [Countable ι]

theorem transfer_moment (b : HilbertBasis ι ℝ E) (had : ∀ i, Adapted F (c i))
    (hc : ∀ i ω, IsCadlag (fun t => c i t ω))
    (he : ∀ᵐ ω ∂P, ∀ i t, inner ℝ (b i) (M t ω) = c i t ω) (hq : 1 ≤ q)
    (h : ∀ u, (∫⁻ ω in G, peak (size (rectangle u c)) T ω ^ q ∂P) ≤ B) :
    (∫⁻ ω in G, peak (size M) T ω ^ q ∂P) ≤ B := by
  classical
  have hq' : 0 ≤ q := by linarith
  let L := fun u ω => peak (size (rectangle u c)) T ω ^ q
  have hm : Monotone L := fun _ _ huv ω => ENNReal.rpow_le_rpow (rectangle_mono c T huv ω) hq'
  have ha (u) : AEMeasurable (L u) (P.restrict G) :=
    ((rectangle_peak_meas had hc u T).pow_const _).aemeasurable
  refine le_trans (b := ∫⁻ ω in G, ⨆ u, L u ω ∂P) (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_of_ae he] with ω hω
    simpa only [L,ENNReal.iSup_rpow_of_nonneg hq'] using
      ENNReal.rpow_le_rpow (peak_le b hω T) hq'
  · rw [lintegral_iSup_directed ha hm.directed_le]
    exact iSup_le h

theorem transfer_prob (b : HilbertBasis ι ℝ E)
    (he : ∀ᵐ ω ∂P, ∀ i t, inner ℝ (b i) (M t ω) = c i t ω) (hl : 0 < ℓ)
    (h : ∀ u : Finset ι, P (G ∩ {ω | ∃ t ≤ T, ℓ^2 < ∑ i ∈ u, (c i t ω)^2}) ≤ B) :
    P (G ∩ {ω | ENNReal.ofReal ℓ < peak (size M) T ω}) ≤ B := by
  classical
  let D (u : Finset ι) := G ∩ {ω | ∃ t ≤ T, ℓ^2 < ∑ i ∈ u, (c i t ω)^2}
  have hm : Monotone D := by
    rintro u v huv ω ⟨hw,t,ht,hh⟩
    exact ⟨hw,t,ht,hh.trans_le (sum_mono c t ω huv)⟩
  refine le_trans (b := P (⋃ u, D u)) (measure_mono_ae ?_) ?_
  · filter_upwards [he] with ω hω
    rintro ⟨hg,hp⟩
    simp only [mem_ofPred_eq,peak,lt_iSup_iff,size,← ofReal_norm] at hp
    obtain ⟨t,ht,ht'⟩ := hp
    have hh : ℓ < ‖M t ω‖ := lt_of_not_ge fun h' =>
      ht'.not_ge (ENNReal.ofReal_le_ofReal h')
    have hsq : ℓ^2 < ‖M t ω‖^2 := by nlinarith
    obtain ⟨u,hu⟩ := ((sq_limit b hω t).eventually (lt_mem_nhds hsq)).exists
    exact mem_iUnion.mpr ⟨u,hg,t,ht,hu⟩
  · rw [hm.measure_iUnion]
    exact iSup_le h

end Unified.Tail
