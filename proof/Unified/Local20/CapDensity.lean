import Unified.Local20.CapPositive

/-! A locally finite nonnegative adapted density on the unit window.
Adaptedness is stated at each time. Only the noise input must be predictable. -/
open MeasureTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology InnerProductSpace
noncomputable section
namespace Unified.Local20.Cap
open Unified.Stable Unified.Local20.Band
open scoped Unified.Conv

theorem density_pair {q f : Field} {c : ℝ} (hc : 0 ≤ c)
    (hm : Measurable q) (hi : Integrable q slab) (hp : ∀ᵐ y ∂slab, 0 ≤ q y)
    (hf : Measurable f) (hf' : ∀ y, f y ∈ Icc (0:ℝ) 1) :
    let v := fun y => f y - c * J c f y
    Integrable (fun y => mix slab id q y * v y) slab ∧
    Integrable (fun y => q y * J c f y) slab ∧
    (∫ y, mix slab id q y * v y ∂slab) = (∫ y, q y * J c f y ∂slab) ∧
    0 ≤ ∫ y, q y * J c f y ∂slab := by
  let v := fun y => f y - c * J c f y
  have hj := test_bounds hc hf hf'
  have hv : Measurable v := hf.sub (measurable_const.mul (J_meas c hf))
  have hv' (y) : ‖v y‖ ≤ 1 := by
    rw [Real.norm_eq_abs,abs_le]
    unfold v
    have hz := mul_nonneg hc (hj y).1
    constructor <;> linarith [(hj y).2,(mass_bounds hc y).2,(hf' y).1,(hf' y).2]
  obtain ⟨hU,eq⟩ := mix_pair measurable_id hm hi hv hv'
  have hr : J 0 v = J c f := funext (resolvent hc hf hf')
  rw [hr] at eq
  refine ⟨hU,hi.mul_bdd (c := 1) (J_meas c hf).aestronglyMeasurable ?_,eq,
    integral_nonneg_of_ae (hp.mono fun y h => mul_nonneg h (hj y).1)⟩
  filter_upwards with y
  rw [Real.norm_of_nonneg (hj y).1]
  have hi' := (K_int c y).mul_bdd (c := 1) hf.aestronglyMeasurable
    (ae_of_all _ fun z => (Real.norm_of_nonneg (hf' z).1).trans_le (hf' z).2)
  exact (integral_mono hi' (K_int c y)
    (fun z => mul_le_of_le_one_right (K_nn _ _ _) (hf' z).2)).trans (K_le hc _)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}

/-- The mass and square norm need be finite only pathwise. -/
structure Density (P : Measure Ω) (F : Filtration ℝ≥0 m) (q : Ω → Field) : Prop where
  meas : Measurable (Function.uncurry q)
  known : ∀ s : ℝ≥0, s ≤ 1 → ∀ y, Measurable[F s] (fun ω => q ω (s,y))
  nonneg : Positive P q
  mass : ∀ᵐ ω ∂P, Integrable (q ω) slab
  square : ∀ᵐ ω ∂P, MemLp (q ω) 2 slab

def data (ξ : Ω → FiniteMeasure ℝ) (q : Ω → Field) (ω : Ω) :=
  Conv.init 1 (ξ ω) + mix slab id (q ω)

theorem density_input {ξ : Ω → FiniteMeasure ℝ} {q : Ω → Field} (hq : Density P F q) :
    ∀ᵐ ω ∂P, Input (data ξ q ω) := by
  filter_upwards [hq.mass,hq.nonneg] with ω hi hp
  exact add_input (initial _) (density
    (hq.meas.comp (measurable_const (a := ω) |>.prodMk measurable_id)) hi hp)

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Index} {D : MarkedPRM a P F} {k : Cut}
    {κ : Type*} [Countable κ] {d : HilbertBasis κ ℝ Conv.Space}
    {b q : Ω → Field} {B R : ℝ} {H : ℝ≥0 → Ω → ℝ → ℝ}
    {ξ : Ω → FiniteMeasure ℝ} {Z : ℝ≥0 → Ω → Conv.Space}

theorem density_positive (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hb : Coefficient P B b) (hs : Supported P R b) (pb : Tail.Pred F (readField b))
    (_hξ : Measurable[F 0] ξ) (hq : Density P F q)
    (p : PredictableField F H) (hf : ∀ᵐ ω ∂P, MemLp (view H ω) 2 slab)
    (j : Tail.Jump d D (rawDriver (linearInput b (view H))) 0 1 (band k) Z)
    (u : ∀ᵐ ω ∂P, (data ξ q ω + (Z 1 ω - potential a k.hi (linearInput b (view H) ω)) :
        Conv.Space) =ᵐ[slab] view H ω) : Positive P (view H) :=
  positive hB hR hb hs pb p hf (density_input hq) j u

end Unified.Local20.Cap
