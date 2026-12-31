import Unified.Local20.Construct

/-! Same-noise uniqueness in the integrable weighted class, modulo the
slab measure. This does not identify laws of nonlinear weak solutions. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {b X Y : Ω → Field} {S : Ω → Hilbert} {M N : ℝ≥0 → Ω → Hilbert}
    {ι : Type*} [Countable ι] {e : HilbertBasis ι ℝ Hilbert}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem jump_unique {a : Stable.Index} {D : Stable.MarkedPRM a P F}
    (hb : Coefficient P (threshold a.val (stableCost a)) b)
    (pb : Tail.Pred F (readField b))
    (p : Tail.Pred F (readField X)) (q : Tail.Pred F (readField Y))
    (hx : FiniteWeighted P 2 X) (hy : FiniteWeighted P 2 Y)
    (hu : Mild P S M X) (hv : Mild P S N Y)
    (j : Tail.Jump e D (driver (linearInput b X)) 0 1 univ M)
    (k : Tail.Jump e D (driver (linearInput b Y)) 0 1 univ N) :
    ∀ᵐ ω ∂P, X ω =ᵐ[slab] Y ω := by
  have ha := zero_lt_one.trans a.property.1
  have pr : Tail.Pred F (readField (forcing b X 0)) := by rw [forcing_zero]; exact linear_pred pb p
  have jr : Tail.Jump e D (driver (forcing b X 0)) 0 1 univ M := by rw [forcing_zero]; exact j
  have h := jump_comparison (G := F 0) le_rfl hb hu hv hx hy (zero_weighted P ha) pr
    (linear_pred pb q) jr k
  have hz : normAt a.val (0 : Ω → Field) = 0 := by
    funext ω
    simp only [normAt,wNorm,Pi.zero_apply,smul_zero,eLpNorm'_zero ha,ENNReal.toReal_zero]
  rw [hz,condExp_zero] at h
  have hh : P[normAt 2 (X-Y) | F 0] ≤ᵐ[P] 0 := by
    filter_upwards [h] with ω hw
    simpa only [Pi.zero_apply,mul_zero] using hw
  have hle := integral_mono_ae integrable_condExp (integrable_zero _ _ _) hh
  rw [integral_condExp (F.le 0)] at hle
  simp only [Pi.zero_apply,integral_zero] at hle
  have hd := finite_sub_pred p q hx hy
  have hnn (ω) : 0 ≤ normAt 2 (X-Y) ω := wNorm_nonneg _ _
  have he := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hd.integrable).mp
    (le_antisymm hle (integral_nonneg hnn))
  filter_upwards [he,hd.finite,hd.meas] with ω hw hf hm
  have h0 : eLpNorm' (weight • (X-Y) ω) 2 slab = 0 := by
    change (eLpNorm' (weight • (X-Y) ω) 2 slab).toReal = 0 at hw
    rw [← ENNReal.ofReal_toReal hf,hw,ENNReal.ofReal_zero]
  have heq := ae_eq_zero_of_eLpNorm'_eq_zero (by norm_num)
    (measurable_weight.smul hm).aestronglyMeasurable h0
  filter_upwards [heq,slab_time_ae] with z h1 h2
  change weight z * (X ω z - Y ω z) = 0 at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (weight_pos h2.2 z.2).ne')

end Unified.Local20

#check Unified.Local20.jump_unique
#print axioms Unified.Local20.jump_unique
