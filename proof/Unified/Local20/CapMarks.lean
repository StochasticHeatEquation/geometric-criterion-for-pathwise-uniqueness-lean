import Unified.Local20.CapConcrete

/-! Recover signs at the actual noise atoms from the predictable
density. This includes random atoms at insertion times. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H V : ℝ≥0 → Ω → ℝ → ℝ}

theorem positive_box (h : Positive P (view H)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box 1 univ, 0 ≤ H z.1 ω z.2 := by
  filter_upwards [h] with ω hw
  rw [unit_slab,← map_box,embedding.ae_map_iff] at hw
  simpa [view,Couple.Lip.slice,embed] using hw

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} (D : MarkedPRM a P F) (k : Cut)

theorem positive_atoms (p : PredictableField F H) (h : Positive P (view H)) :
    ∀ᵐ ω ∂P, ∀ z : Point, D.N ω {z} ≠ 0 → z ∈ band k → z.1 ∈ Ioc (0:ℝ≥0) 1 →
      0 ≤ H z.1 ω z.2.1 := by
  let g := negative (view H)
  have hp : Tail.Pred F (readField (view H)) := by rw [read_view]; exact p
  have pg : Tail.Pred F (readField g) :=
    hp.comp (f := fun r => max (-r) 0) (by fun_prop)
  have hm (ω : Ω) : Measurable (g ω) :=
    (Couple.Lip.slice_meas (show Tail.Pred F H from p) ω).neg.max measurable_const
  have hz : ∀ᵐ ω ∂P, g ω =ᵐ[slab] 0 := by
    filter_upwards [h] with ω hw
    filter_upwards [hw] with y hy using max_eq_right (neg_nonpos.mpr hy)
  have hi : ∀ᵐ ω ∂P, Measurable (g ω) ∧ Integrable (g ω) slab :=
    hz.mono fun ω he => ⟨hm ω,(integrable_zero _ _ _).congr he.symm⟩
  have hc : (∫⁻ ω, Tail.clock a.val 0 1 (readField g) ω ^ (1/a.val) ∂P) < ∞ := by
    have he : ∀ᵐ ω ∂P, Tail.clock a.val 0 1 (readField g) ω ^ (1/a.val) = (0:ℝ≥0∞) := by
      filter_upwards [hz] with ω hw
      rw [scalar_clock (g := g) (ω := ω) _ (hm ω)]
      exact eLpNorm'_eq_zero_of_ae_zero (zero_lt_one.trans a.property.1) hw
    rw [lintegral_congr_ae he,lintegral_zero]
    exact ENNReal.zero_lt_top
  obtain ⟨hI,h0⟩ := literal_center D k pg hi hc
  have hnn (ω : Ω) (z : Point) : 0 ≤ lift k (g ω) z := by
    unfold lift
    split
    · exact mul_nonneg (mark_nonneg _ _) (le_max_right _ _)
    · exact le_rfl
  have he : ∀ᵐ ω ∂P, D.value (slice k g) 1 ω = ∫ z, lift k (g ω) z ∂D.N ω := by
    filter_upwards [hz,(literal D k pg hi).2] with ω hw hl
    rw [hl.2,integral_congr_ae hw]
    simp
  have hge := he.mono fun ω hw => (integral_nonneg (hnn ω)).trans_eq hw.symm
  have hzero := (integral_eq_zero_iff_of_nonneg_ae hge hI).mp h0
  filter_upwards [he,hzero,(literal D k pg hi).2] with ω hw hz' hl z ha hb ht
  have hnull := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ (hnn ω)) hl.1).mp
    (hw.symm.trans hz')
  have heq := MarkedPRM.forall_atoms_of_ae hnull z ha
  have hpos : 0 < z.2.2 := k.pos.trans (show z.2.2 ∈ Ioc k.lo k.hi from hb).1
  change z.2.2 ∈ Ioc k.lo k.hi at hb
  simp only [lift,ht,ite_true,mark,indicator_of_mem hb,max_eq_left hpos.le,
    smul_eq_mul,Pi.zero_apply,g,negative,view,Couple.Lip.slice,xy,Real.toNNReal_coe] at heq
  exact neg_nonpos.mp ((le_max_left _ _).trans_eq
    ((mul_eq_zero.mp heq).resolve_left hpos.ne'))

theorem deposits {c : ℝ≥0 → Ω → ℝ → ℝ} (hc : ∀ s ω x, 0 ≤ c s ω x)
    (p : PredictableField F H) (h : Positive P (view H)) :
    ∀ᵐ ω ∂P, ∀ z : Point, D.N ω {z} ≠ 0 → z ∈ band k → z.1 ∈ Ioc (0:ℝ≥0) 1 →
      0 ≤ z.2.2 * (c z.1 ω z.2.1 * H z.1 ω z.2.1) := by
  filter_upwards [positive_atoms D k p h] with ω hw z ha hb ht
  exact mul_nonneg (k.pos.trans (show z.2.2 ∈ Ioc k.lo k.hi from hb).1).le
    (mul_nonneg (hc _ _ _) (hw z ha hb ht))

end Unified.Local20.Cap
