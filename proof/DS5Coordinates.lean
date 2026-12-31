import DS5Scale

/-! Two concrete sources of small coordinate oscillation. In the stable
    branch sizes are in original units. No uniformity over the coordinate
    index is asserted or used. -/
noncomputable section
open MeasureTheory Set Filter Topology Unified Unified.Couple Unified.Stable SheTheorem
open Dot03Separation
open scoped NNReal ENNReal
namespace DS5.Detection
set_option maxHeartbeats 1000000

variable {Δ : Type*} [m : MeasurableSpace Δ] {Q : Measure Δ}
  {Z : Δ → ℝ} {a : Index} {F : Filtration ℝ≥0 m} {d L : ℝ}

theorem edit_ac (e : Edit Q Z d L) : QuasiMeasurePreserving e.T (Q.restrict e.C) Q := by
  refine ⟨e.meas,?_⟩
  rw [e.law]
  exact withDensity_absolutelyContinuous _ _

theorem white_rect_bound {B : Set (ℝ × ℝ)} (hB : volume B ≠ ∞)
    (hpos : 0 < volume.real B) (j : WhiteIndex) :
    |volume.real ((whiteRect j).carrier ∩ B) / Real.sqrt (volume.real B)| ≤
      Real.sqrt (volume.real B) := by
  rw [abs_of_nonneg (div_nonneg measureReal_nonneg (Real.sqrt_nonneg _))]
  apply (div_le_iff₀ (Real.sqrt_pos.mpr hpos)).mpr
  rw [Real.mul_self_sqrt hpos.le]
  exact measureReal_mono inter_subset_right hB

theorem jump_off {p : Point} {j : JumpIndex} (hp : p.2.2 ≤ ((j.1:ℝ)+1)⁻¹) :
    p ∉ (jumpCell a j).carrier := fun h => hp.not_gt h.1.2.2.1

theorem jump_kept [IsProbabilityMeasure Q] (D : MarkedPRM a Q F) (e : Edit Q Z d L)
    {δ : ℝ} (j : JumpIndex) (small : δ < ((j.1:ℝ)+1)⁻¹)
    (he : ∀ᵐ x ∂Q.restrict e.C, x ∈ e.plus →
      ∃ p p' : Point, p.2.2 ≤ δ ∧ p'.2.2 ≤ δ ∧
        D.N (e.T x) + Measure.dirac p = D.N x + Measure.dirac p') :
    ∀ᵐ x ∂Q.restrict e.C, x ∈ e.plus → jumpCode D (e.T x) j = jumpCode D x j := by
  let B := jumpCell a j
  filter_upwards [he,ae_restrict_of_ae (D.version B),(edit_ac e).ae (D.version B)]
    with x hx h₁ h₂
  intro h
  obtain ⟨p,p',hp,hp',eq⟩ := hx h
  have out : p ∉ B.carrier := jump_off (hp.trans small.le)
  have out' : p' ∉ B.carrier := jump_off (hp'.trans small.le)
  have same := congrArg (fun ν : Measure Point => ν B.carrier) eq
  simp only [Measure.add_apply,Measure.dirac_apply' _ B.measurable,
    indicator_of_notMem out,indicator_of_notMem out',add_zero] at same
  have hh : D.count B (e.T x) = D.count B x := Nat.cast_injective
    (h₂.symm.trans (same.trans h₁))
  exact congrArg (fun n : ℕ => (n:ℝ)) hh

variable {ι : Type*} {l : Filter ι}
  {Ω : ι → Type*} [mm : ∀ n, MeasurableSpace (Ω n)]
  {P : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
  {V : ∀ n, Ω n → ℝ} {N : ι → ℕ} {δ : ι → ℝ}
  (E : ∀ n, Fin (N n) → Edit (P n) (V n) d L) {G : ∀ n, Filtration ℝ≥0 (mm n)}

theorem from_white_shift (W : ∀ n, WhiteNoise (P n) (G n))
    (hz : Tendsto δ l (𝓝 0)) (B : ∀ n, Fin (N n) → Set (ℝ × ℝ))
    (hf : ∀ n i, volume (B n i) ≠ ∞) (hp : ∀ n i, 0 < volume.real (B n i))
    (hb : ∀ n i, Real.sqrt (volume.real (B n i)) ≤ δ n)
    (shift : ∀ n i j, ∀ᵐ x ∂(P n).restrict (E n i).C, x ∈ (E n i).plus →
      whiteCode (W n) ((E n i).T x) j = whiteCode (W n) x j +
        volume.real ((whiteRect j).carrier ∩ B n i) / Real.sqrt (volume.real (B n i))) :
    CoordSmall E (fun n => whiteCode (W n)) l := by
  intro j ε hε
  filter_upwards [hz.eventually (gt_mem_nhds hε)] with n hn
  intro i
  filter_upwards [shift n i j] with x hx
  intro h
  rw [hx h,add_sub_cancel_left]
  exact ((white_rect_bound (hf n i) (hp n i) j).trans (hb n i)).trans_lt hn

theorem from_single_mark (D : ∀ n, MarkedPRM a (P n) (G n))
    (hz : Tendsto δ l (𝓝 0))
    (he : ∀ n i, ∀ᵐ x ∂(P n).restrict (E n i).C, x ∈ (E n i).plus →
      ∃ p p' : Point, p.2.2 ≤ δ n ∧ p'.2.2 ≤ δ n ∧
        (D n).N ((E n i).T x) + Measure.dirac p = (D n).N x + Measure.dirac p') :
    CoordSmall E (fun n => jumpCode (D n)) l := by
  intro j ε hε
  have hpos : 0 < ((j.1:ℝ)+1)⁻¹ := by positivity
  filter_upwards [hz.eventually (gt_mem_nhds hpos)] with n hn
  intro i
  filter_upwards [jump_kept (D n) (E n i) j hn (he n i)] with x hx
  intro h
  simpa only [hx h,sub_self,abs_zero] using hε

#print axioms edit_ac
#print axioms white_rect_bound
#print axioms jump_off
#print axioms jump_kept
#print axioms from_white_shift
#print axioms from_single_mark
end DS5.Detection
