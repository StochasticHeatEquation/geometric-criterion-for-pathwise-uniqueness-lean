import Unified.Paths
import Mathlib.MeasureTheory.Measure.Map

open MeasureTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19.Killed
universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
  {t T : ℝ≥0} {C D : Set Ω} {Θ : Ω → Ω}

abbrev Process (Ω : Type*) := ℝ≥0 → Ω → ℝ

/-- Only the restriction to C is used. Any measurable extension on the
complement gives the same conclusions. -/
structure Transport (P : Measure Ω) (C : Set Ω) (Θ : Ω → Ω) : Prop where
  meas : AEMeasurable Θ (P.restrict C)
  dom : ∃ K : ℝ≥0, (P.restrict C).map Θ ≤ (K : ℝ≥0∞) • P

theorem Transport.pull (h : Transport P C Θ) {p : Ω → Prop} (hp : ∀ᵐ w ∂P, p w) :
    ∀ᵐ w ∂P.restrict C, p (Θ w) := by
  obtain ⟨K,hK⟩ := h.dom
  exact ae_of_ae_map (p := p) h.meas (ae_mono hK (Measure.ae_smul_measure hp _))

theorem transport_id (P : Measure Ω) (C : Set Ω) : Transport P C id := by
  refine ⟨measurable_id.aemeasurable,1,?_⟩
  simpa using (Measure.restrict_le_self (μ := P) (s := C))

/-- Dense deterministic times require an extra observation at T. A jump
at T need not be detected by the times strictly to its left. -/
theorem right_grid_eq {x y : ℝ≥0 → ℝ}
    (hx : IsRightContinuousOn x (Icc t T)) (hy : IsRightContinuousOn y (Icc t T))
    (last : x T = y T)
    (grid : ∀ n : ℕ, denseSeq ℝ≥0 n ∈ Icc t T →
      x (denseSeq ℝ≥0 n) = y (denseSeq ℝ≥0 n)) :
    ∀ s ∈ Icc t T, x s = y s := by
  intro s hs
  rcases hs.2.eq_or_lt with e|lt
  · rw [e]
    exact last
  by_contra ne
  have away : ∀ᶠ v in 𝓝[Icc t T ∩ Ioi s] s, x v - y v ≠ 0 :=
    ((hx s hs).tendsto.sub (hy s hs).tendsto).eventually_ne (sub_ne_zero.mpr ne)
  obtain ⟨U,hU,hsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp away
  have right : U ∈ 𝓝[>] s := mem_nhdsWithin_of_mem_nhds hU
  obtain ⟨b,hb,inside⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp right
  obtain ⟨_,⟨n,rfl⟩,lo,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_between (lt_min hb lt)
  have hl := lt_min_iff.mp hi
  have mem : denseSeq ℝ≥0 n ∈ Icc t T := ⟨hs.1.trans lo.le,hl.2.le⟩
  exact (hsub ⟨inside ⟨lo,hl.1⟩,mem,lo⟩) (sub_eq_zero.mpr (grid n mem))

def Right (P : Measure Ω) (t T : ℝ≥0) (X : Process Ω) : Prop :=
  ∀ᵐ w ∂P, IsRightContinuousOn (fun s => X s w) (Icc t T)

def FixedPull (P : Measure Ω) (C : Set Ω) (Θ : Ω → Ω)
    (t T : ℝ≥0) (X Y : Process Ω) : Prop :=
  ∀ s ∈ Icc t T, ∀ᵐ w ∂P.restrict C, X s (Θ w) = Y s w

theorem simultaneous (h : Transport P C Θ) (ht : t ≤ T)
    {X Y : Process Ω} (hx : Right P t T X) (hy : Right P t T Y)
    (he : FixedPull P C Θ t T X Y) :
    ∀ᵐ w ∂P.restrict C, ∀ s ∈ Icc t T, X s (Θ w) = Y s w := by
  have g : ∀ᵐ w ∂P.restrict C, ∀ n : ℕ, denseSeq ℝ≥0 n ∈ Icc t T →
      X (denseSeq ℝ≥0 n) (Θ w) = Y (denseSeq ℝ≥0 n) w := by
    refine ae_all_iff.mpr fun n => ?_
    by_cases hs : denseSeq ℝ≥0 n ∈ Icc t T
    · exact (he _ hs).mono fun _ hw _ => hw
    exact ae_of_all _ fun _ e => (hs e).elim
  filter_upwards [h.pull (p := fun w => IsRightContinuousOn (fun s => X s w) (Icc t T)) hx,
    ae_restrict_of_ae hy,he T ⟨ht,le_rfl⟩,g] with w x y e a
  exact right_grid_eq x y e a

def success (C : Set Ω) (Y M : Process Ω) (t T : ℝ≥0) (f g : ℝ≥0 → ℝ) : Set Ω :=
  {w | w ∈ C ∧ ∀ s ∈ Icc t T, f s ≤ Y s w ∧ M s w ≤ g s}

def flag (C : Set Ω) (Y M : Process Ω) (t T : ℝ≥0) (f g : ℝ≥0 → ℝ) :=
  (success C Y M t T f g).indicator (fun _ => (1:ℝ))

/-- The thresholds can even be arbitrary deterministic functions. The
original continuous f,g and the non-strict inequalities are included. -/
theorem success_pullback_fixed (h : Transport P C Θ) (hc : MeasurableSet C)
    (maps : MapsTo Θ C D) (ht : t ≤ T)
    {Ym Yp Mm Mp : Process Ω}
    (ym : Right P t T Ym) (yp : Right P t T Yp)
    (mm : Right P t T Mm) (mp : Right P t T Mp)
    (ey : FixedPull P C Θ t T Ym Yp) (em : FixedPull P C Θ t T Mm Mp) :
    ∀ᵐ w ∂P.restrict C, ∀ f g : ℝ≥0 → ℝ,
      flag D Ym Mm t T f g (Θ w) = flag C Yp Mp t T f g w := by
  filter_upwards [ae_restrict_mem hc,simultaneous h ht ym yp ey,simultaneous h ht mm mp em]
    with w hw y m' f g
  have e : Θ w ∈ success D Ym Mm t T f g ↔ w ∈ success C Yp Mp t T f g := by
    constructor
    · rintro ⟨_,b⟩
      refine ⟨hw,fun s hs => ?_⟩
      rw [← y s hs,← m' s hs]
      exact b s hs
    rintro ⟨_,b⟩
    refine ⟨maps hw,fun s hs => ?_⟩
    rw [y s hs, m' s hs]
    exact b s hs
  unfold flag
  by_cases a : w ∈ success C Yp Mp t T f g
  · rw [indicator_of_mem (e.mpr a),indicator_of_mem a]
  rw [indicator_of_notMem (mt e.mp a),indicator_of_notMem a]

end SHEUnified.Group19.Killed
end

#check @SHEUnified.Group19.Killed.Transport.pull
#print axioms SHEUnified.Group19.Killed.Transport.pull
#check @SHEUnified.Group19.Killed.right_grid_eq
#print axioms SHEUnified.Group19.Killed.right_grid_eq
#check @SHEUnified.Group19.Killed.simultaneous
#print axioms SHEUnified.Group19.Killed.simultaneous
#check @SHEUnified.Group19.Killed.success_pullback_fixed
#print axioms SHEUnified.Group19.Killed.success_pullback_fixed
