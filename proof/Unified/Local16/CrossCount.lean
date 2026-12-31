import Unified.Local16.Cross

/-! The selected count is either zero or one. The proof uses time
simplicity of the original point process, transferred by Q ≪ P. -/
open MeasureTheory Set Filter Topology Real Unified.Stable Unified.Stable.Laplace
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P Q : Measure Ω} [IsProbabilityMeasure P] (D : MarkedPRM a P F)
  {Z : ℝ≥0 → Ω → ℝ} {R : Ω → ℝ≥0 → ℝ → ℝ} {T : ℝ≥0} {b w : ℝ}

def picked (D : MarkedPRM a P F) (T : ℝ≥0) (k : Ω × Point → ℝ) (ω : Ω) :=
  D.N ω {p : Point | k (ω,p) = 1 ∧ p.1 ≤ T}

theorem picked_meas {k : Ω × Point → ℝ} (hk : MarkedPredictable F k) (hac : Q ≪ P)
    (T : ℝ≥0) : AEMeasurable (picked D T k) Q := by
  let E := {z : Ω × Point | k z = 1 ∧ z.2.1 ≤ T}
  have hp : Shift.predSet F E := by
    let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
    have ht : MeasurableSet {p : ℝ≥0 × Ω | p.1 ≤ T} :=
      SheTheorem.Picard.predictable_time (F := F) (show MeasurableSet (Iic T) from measurableSet_Iic)
    exact (measurableSet_eq_fun hk measurable_const).inter (measurable_fst ht)
  exact (Shift.count_lift D hp).1.mono_ac hac

theorem picked_eq {k : Ω × Point → ℝ} (hk : MarkedPredictable F k)
    (h₀ : ∀ z, k z = 0 ∨ k z = 1) (T : ℝ≥0) (ω : Ω) :
    (∫⁻ p in before T, ENNReal.ofReal (k (ω,p)) ∂D.N ω) = picked D T k ω := by
  let B := {p : Point | k (ω,p) = 1}
  have hm : MeasurableSet B := measurableSet_eq_fun
    (hk.measurable.comp measurable_prodMk_left) measurable_const
  have he : (fun p => ENNReal.ofReal (k (ω,p))) = B.indicator (fun _ => (1:ℝ≥0∞)) := by
    funext p
    rcases h₀ (ω,p) with h|h <;> simp [B,h]
  rw [he,lintegral_indicator hm,setLIntegral_const,one_mul,Measure.restrict_apply hm]
  rfl

def gapCross (D : MarkedPRM a P F) (Z : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (b w : ℝ) : Set Ω :=
  {ω | ∃ p : Point, D.N ω {p} ≠ 0 ∧ 0 < p.1 ∧ p.1 ≤ T ∧
    (∀ s < p.1, Z s ω ≤ exp b) ∧ Function.leftLim (fun t => Z t ω) p.1 < exp b ∧
    exp (b+w) < Z p.1 ω}

theorem picked_cross (hac : Q ≪ P) (hc : ∀ᵐ ω ∂Q, IsCadlag (fun t => Z t ω))
    (hl : ∀ᵐ ω ∂Q, ∀ t, 0 < t → t ≤ T → 0 < Function.leftLim (fun s => Z s ω) t)
    (hr : ∀ ω t y, 0 ≤ R ω t y)
    (hj : ∀ᵐ ω ∂Q, ∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      Z p.1 ω = Function.leftLim (fun t => Z t ω) p.1 * (1 + p.2.2 * R ω p.1 p.2.1))
    (b : ℝ) (hw : 0 ≤ w) :
    picked D T (jumpTest R (barrier Z b) w) =ᵐ[Q]
      (gapCross D Z T b w).indicator (fun _ => (1:ℝ≥0∞)) := by
  have hz := D.N_null_of_intensity_null (measurableSet_eq_fun measurable_fst measurable_const)
    (time_fibre_null a 0)
  filter_upwards [hc,hl,hj,(time_simple D).filter_mono hac.ae_le,
    D.all_atoms_positive.filter_mono hac.ae_le,(unit_singletons D).filter_mono hac.ae_le,
    D.all_atoms_ge_one.filter_mono hac.ae_le,hz.filter_mono hac.ae_le]
    with ω hc' hl' hj' ht hp hu ha hz'
  let B := {p : Point | jumpTest R (barrier Z b) w (ω,p) = 1 ∧ p.1 ≤ T}
  have hf (p : Point) (h : D.N ω {p} ≠ 0) (hs : 0 < p.1) (hT : p.1 ≤ T) :=
    select_iff (b := b) (w := w) hc' hs (hl' _ hs hT) (hr ω p.1 p.2.1) (hp p h) (hj' p h hs hT)
  have hg : ∀ᵐ p ∂D.N ω, D.N ω {p} ≠ 0 ∧ 0 < p.1 := by
    filter_upwards [hu,measure_eq_zero_iff_ae_notMem.mp hz'] with p h ht'
    exact ⟨h.trans_ne one_ne_zero,pos_of_ne_zero ht'⟩
  change D.N ω B = _
  by_cases h : ω ∈ gapCross D Z T b w
  · rw [indicator_of_mem h]
    obtain ⟨p,hp',hs,hT,h₁,h₂,h₃⟩ := h
    have hB : {p} ⊆ B := singleton_subset_iff.mpr ⟨(hf p hp' hs hT).mpr ⟨h₁,h₂,h₃⟩,hT⟩
    refine le_antisymm ((measure_mono_ae ?_).trans (ht _ hs)) ((ha p hp').trans (measure_mono hB))
    filter_upwards [hg] with q hq hmem
    obtain ⟨k₁,_,k₃⟩ := (hf q hq.1 hq.2 hmem.2).mp hmem.1
    exact selected_time_unique (p := q) (q := p) (Z := Z) (ω := ω) hw ⟨k₁,k₃⟩ ⟨h₁,h₃⟩
  · rw [indicator_of_notMem h,measure_eq_zero_iff_ae_notMem]
    filter_upwards [hg] with p hp' hmem
    exact h ⟨p,hp'.1,hp'.2,hmem.2,(hf p hp'.1 hp'.2 hmem.2).mp hmem.1⟩

end Unified.Local16
