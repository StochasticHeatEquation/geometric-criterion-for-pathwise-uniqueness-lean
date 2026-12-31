import Unified.DotTakeover.GroupClockVector

/- Both integrals use exactly the given driver and L²(Q).
   The initial signed heat field is a Jordan difference. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Unified.Conv InnerProductSpace
noncomputable section
namespace Unified.Local20.SignedCut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {σ : Ω → SignedMeasure ℝ} {b X H : Ω → Field} {a B N : ℝ}
    {M : ℝ≥0 → Ω → Conv.Space} {J L : ℝ≥0 → Ω → Hilbert}

theorem mean_iff (px : Tail.Pred F (readField X)) : Mean P X ↔ (∫⁻ w, eLpNorm (weight • X w) 2 slab ∂P) < ∞ := by
  have hm (w) : AEStronglyMeasurable (weight * X w) slab :=
    (measurable_weight.mul (extension_meas px w)).aestronglyMeasurable.congr
      (EventuallyEq.rfl.mul (extension_ae X w))
  simp [Mean,eLpNorm,hm]

omit m in
theorem physical_initial (σ : Ω → SignedMeasure ℝ) (w : Ω) :
    physical (initial σ w) =ᵐ[slab] fun p =>
      HeatStart.evolve (posStart (σ w)) p.1 p.2 -
      HeatStart.evolve (negStart (σ w)) p.1 p.2 :=
  (physical_ae _).trans (initial_ae σ w)

omit m in
theorem weighted_initial (σ : Ω → SignedMeasure ℝ) (w : Ω) :
    restrictHeat (initial σ w) =ᵐ[slab] fun p => weight p *
      (HeatStart.evolve (posStart (σ w)) p.1 p.2 -
        HeatStart.evolve (negStart (σ w)) p.1 p.2) := by
  filter_upwards [restrictHeat_ae (initial σ w),initial_ae σ w] with p hp hq
  exact hp.trans (congrArg (weight p * ·) hq)

variable {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem gaussian_truncated_weighted_fixed_point {W : WhiteNoise P F}
    (hi : Integrable (fun w => (σ w).totalVariation.real univ) P)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X))
    (hb : Bound P B N b) (hx : Mean P X)
    (hu : Mild P (fun w => restrictHeat (initial σ w)) L X)
    (hl : Tail.Walsh W e (driver_pred (linear_pred pb px))
      (weighted_finite (by norm_num) le_rfl pb px hb hx) L) :
    ∃ J, Tail.Walsh W e (slab_pred (linear_pred pb px))
      (slab_clock (by norm_num) (signed_clock (by norm_num) le_rfl pb px hb hx).1) J ∧
      Result P σ J L X := by
  obtain ⟨M,j,h,he⟩ := truncated_weighted_white hi pb px hb hx hu hl
  have hf := slab_clock (by norm_num : (0:ℝ)<2)
    (signed_clock (by norm_num) le_rfl pb px hb hx).1
  obtain ⟨J,j'⟩ := Tail.walsh_exists e W (slab_pred (linear_pred pb px)) hf
  exact ⟨J,j',physical_result px h he (walsh_physical (p := linear_pred pb px) j j') j'.1
    (fun w => (j'.2.1 w).isCadlag) j'.zero⟩

theorem stable_truncated_weighted_fixed_point {α : Stable.Index} {D : Stable.MarkedPRM α P F}
    (hi : Integrable (fun w => (σ w).totalVariation.real univ) P)
    (pb : Tail.Pred F (readField b)) (px : Tail.Pred F (readField X))
    (hb : Bound P B N b) (hx : Mean P X)
    (hu : Mild P (fun w => restrictHeat (initial σ w)) L X)
    (hl : Tail.Jump e D (driver (linearInput b X)) 0 1 univ L) :
    ∃ J, Tail.Jump e D (slabDriver (linearInput b X)) 0 1 univ J ∧ Result P σ J L X := by
  obtain ⟨M,j,h,he⟩ := truncated_weighted_jump hi pb px hb hx hu hl
  have hf := (signed_clock α.property.1 α.property.2.le pb px hb hx).1
  have hg := slab_clock (zero_lt_one.trans α.property.1) hf
  have p := linear_pred pb px
  obtain ⟨J,j'⟩ := Tail.jump_exists e D (slab_pred p) MeasurableSet.univ hg
  exact ⟨J,j',physical_result px h he (jump_physical MeasurableSet.univ p hf hg j j')
    j'.1 j'.2.1 j'.zero⟩

end Unified.Local20.SignedCut
#print axioms Unified.Local20.SignedCut.mean_iff
#print axioms Unified.Local20.SignedCut.physical_initial
#print axioms Unified.Local20.SignedCut.weighted_initial
#print axioms Unified.Local20.SignedCut.gaussian_truncated_weighted_fixed_point
#print axioms Unified.Local20.SignedCut.stable_truncated_weighted_fixed_point
