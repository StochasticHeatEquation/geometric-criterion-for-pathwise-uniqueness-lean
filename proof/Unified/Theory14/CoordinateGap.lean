import Unified.Theory14.ArrivalBridge

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {Ω : Type}
    {N : ℤ → Ω → Measure Raw} {τ : Ω → WithTop ℝ≥0}
    {X U : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω}

def rawDrift (L : Model D) (x : ℤ → ℝ) (i : ℤ) : ℝ :=
  ((if i - 1 ∈ D then x (i - 1) else 0) + (if i + 1 ∈ D then x (i + 1) else 0)
    - 2 * x i) / (2 * L.l ^ 2) - (∫ z in Ici L.ε, z ∂L.κ) * L.e i * (x i) ^ L.α

/-- Unstopped coordinate equations. The time derivative is needed only
away from arrivals. The left limit and the absence of other jumps will
be supplied separately by the stopped process. -/
structure Coordinates (L : Model D) (T : ℝ≥0) (N : ℤ → Ω → Measure Raw)
    (τ : Ω → WithTop ℝ≥0) (X U : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Prop where
  right : ∀ r : ℝ≥0, r < T → ∀ i ∈ D,
    ContinuousWithinAt (fun t => X (t,ω) i) (Ici r) r
  eqn : ∀ r ∈ Ioo 0 (T : ℝ),
    (∀ a ∈ arrivals L N τ U ω, (a.2.1 : ℝ) ≠ r) → ∀ i ∈ D,
    HasDerivAt (fun t : ℝ => X (t.toNNReal,ω) i) (rawDrift L (X (r.toNNReal,ω)) i) r
  jump : ∀ a ∈ arrivals L N τ U ω, ∀ i ∈ D,
    X (a.2.1,ω) i = U (a.2.1,ω) i + if a.1 = i then a.2.2.1 / L.l else 0

theorem toNNReal_left {t : ℝ} (ht : 0 < t) :
    Tendsto Real.toNNReal (𝓝[<] t) (𝓝[<] t.toNNReal) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨tendsto_real_toNNReal nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds ht)]
    with r hr hr0
  change r.toNNReal < t.toNNReal
  rw [← NNReal.coe_lt_coe,Real.coe_toNNReal r (le_of_lt hr0),Real.coe_toNNReal t ht.le]
  exact hr

theorem right_real {s : ℝ} {i : ℤ}
    (hr : ContinuousWithinAt (fun t => X (t,ω) i) (Ici s.toNNReal) s.toNNReal) :
    ContinuousWithinAt (fun u : ℝ => X (u.toNNReal,ω) i) (Ici s) s := by
  apply hr.comp (f := Real.toNNReal) (continuous_real_toNNReal.continuousWithinAt)
  exact fun _ h => Real.toNNReal_le_toNNReal h

/-- Close a gap at its pre-jump value. At the left endpoint use right
continuity, at the right endpoint the supplied left limit, and in the
interior the coordinate derivative. -/
theorem Coordinates.pre_gap (h : Coordinates L T N τ X U ω)
    (safe : (T : WithTop ℝ≥0) < τ ω)
    (pos : ∀ r : ℝ≥0, (r : WithTop ℝ≥0) < τ ω → ∀ i ∈ D, 0 ≤ X (r,ω) i)
    (left : ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
      Tendsto (fun t => X (t,ω) i) (𝓝[<] r) (𝓝 (U (r,ω) i)))
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ T)
    (quiet : ∀ a ∈ arrivals L N τ U ω, s < (a.2.1 : ℝ) → (a.2.1 : ℝ) < t → False) :
    gap L s t (sample D X ω s) (sample D U ω t) := by
  let w (r : ℝ) := if r = t then U (t.toNNReal,ω) else X (r.toNNReal,ω)
  have tt : t.toNNReal ∈ Ioc 0 T := by
    rw [mem_Ioc,Real.toNNReal_pos,← NNReal.coe_le_coe,Real.coe_toNNReal _ (hs.trans hst.le)]
    exact ⟨hs.trans_lt hst,ht⟩
  have prev := pre_positive safe pos left
  have hpos (r : ℝ) (hr : r ∈ Icc s t) (i : ℤ) (hi : i ∈ D) : 0 ≤ w r i := by
    unfold w
    split
    · exact prev t.toNNReal tt i hi
    · have le : r.toNNReal ≤ T := (Real.toNNReal_le_toNNReal hr.2).trans tt.2
      exact pos _ ((WithTop.coe_le_coe.mpr le).trans_lt safe) i hi
  have deriv (r : ℝ) (hr : r ∈ Ioo s t) (i : ℤ) (hi : i ∈ D) :
      HasDerivAt (fun a => w a i) (rawDrift L (w r) i) r := by
    have eq : w r = X (r.toNNReal,ω) := ite_eq_right hr.2.ne
    rw [eq]
    apply (h.eqn r ⟨hs.trans_lt hr.1,hr.2.trans_le ht⟩ ?_ i hi).congr_of_eventuallyEq
    · filter_upwards [Iio_mem_nhds hr.2] with u hu
      simp [w,(show u < t from hu).ne]
    · intro a ha he
      exact quiet a ha (he ▸ hr.1) (he ▸ hr.2)
  have cont (i : ℤ) (hi : i ∈ D) : ContinuousOn (fun r => w r i) (Icc s t) := by
    intro r hr
    rcases hr.1.eq_or_lt with rfl | hsr
    · have lt : s.toNNReal < T := by
        rw [← NNReal.coe_lt_coe,Real.coe_toNNReal _ hs]
        exact hst.trans_le ht
      apply ((right_real (s := s) (h.right _ lt i hi)).mono Icc_subset_Ici_self).congr_of_eventuallyEq
      · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hst)] with u hu
        simp [w,(show u < t from hu).ne]
      · simp [w,hst.ne]
    rcases hr.2.eq_or_lt with he | hrt
    · subst r
      apply ContinuousWithinAt.mono _ Icc_subset_Iic_self
      rw [← continuousWithinAt_sdiff_self,Iic_sdiff_right,ContinuousWithinAt]
      have hlim := (left _ tt.1 ((WithTop.coe_le_coe.mpr tt.2).trans safe.le) i hi).comp
        (toNNReal_left (hs.trans_lt hst))
      rw [show w t = U (t.toNNReal,ω) by simp [w]]
      apply hlim.congr'
      filter_upwards [self_mem_nhdsWithin] with u hu
      simp [w,(show u < t from hu).ne]
    · exact (deriv r ⟨hsr,hrt⟩ i hi).continuousAt.continuousWithinAt
  have hg := gap_of_coordinates (L := L) hst.le w hpos cont deriv
  simpa only [sample,w,ite_eq_right hst.ne,ite_true] using hg

end Unified.Theory14.Dual
