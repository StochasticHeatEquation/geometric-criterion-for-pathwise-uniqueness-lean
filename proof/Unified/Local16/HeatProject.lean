import Unified.Local16.Causal
import Unified.ConvIntegrand

/-! The concrete causal projection on space-time L². The indicator
linear map uses the mask argument from Unified.PoissonMartingale. -/
open MeasureTheory Set Filter Topology Unified.Stable Unified.Conv
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16.Control

open SheTheorem (restrictL2 restrictL2_ae continuous_restrictL2)

def restrictLinear {α : Type*} [MeasurableSpace α] {μ : Measure α} {B : Set α}
    (h : MeasurableSet B) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ where
  toFun := restrictL2 h
  map_add' g k := by
    apply Lp.ext
    filter_upwards [restrictL2_ae h (g+k), Lp.coeFn_add g k,
      Lp.coeFn_add (restrictL2 h g) (restrictL2 h k), restrictL2_ae h g,
      restrictL2_ae h k] with x hv ha hr hg hk
    rw [hv,hr]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ha, Pi.add_apply, Pi.add_apply, hg, hk, indicator_of_mem hx, indicator_of_mem hx]
    · simp [hx,hg,hk]
  map_smul' r g := by
    apply Lp.ext
    filter_upwards [restrictL2_ae h (r • g), Lp.coeFn_smul r g,
      Lp.coeFn_smul r (restrictL2 h g), restrictL2_ae h g] with x hv ha hr hg
    rw [RingHom.id_apply, hv,hr]
    by_cases hx : x ∈ B
    · rw [indicator_of_mem hx, ha, Pi.smul_apply, Pi.smul_apply, hg, indicator_of_mem hx]
    · simp [hx,hg]
  cont := continuous_restrictL2 h

def through (r : ℝ≥0) : Space →L[ℝ] Space :=
  restrictLinear (show MeasurableSet {p : ℝ × ℝ | p.1 ≤ (r:ℝ)} from
    measurableSet_le measurable_fst measurable_const)

theorem through_ae (r : ℝ≥0) (f : Space) :
    (through r f : ℝ × ℝ → ℝ) =ᵐ[volume] {p : ℝ × ℝ | p.1 ≤ (r:ℝ)}.indicator f :=
  restrictL2_ae (measurableSet_le measurable_fst measurable_const) f

theorem through_atom {r s : ℝ≥0} (hrs : r ≤ s) (T : ℝ≥0) (y : ℝ) :
    through r (atom T s y) = 0 := by
  apply Lp.ext
  filter_upwards [through_ae r (atom T s y),atom_ae T s y,Lp.coeFn_zero ℝ 2
    (volume : Measure (ℝ × ℝ))] with p he hp hz
  rw [he,hz]
  by_cases hx : p.1 ≤ (r:ℝ)
  · rw [indicator_of_mem hx,hp,ite_eq_right (fun h => h.1.not_ge
      (hx.trans (NNReal.coe_le_coe.mpr hrs)))]
    rfl
  · exact indicator_of_notMem hx _

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} {D : MarkedPRM a P F}
  {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : FiniteMeasure ℝ}

def heatInput (T : ℝ≥0) (γ : ℝ) (u : Paths.Field Ω) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  Unified.Conv.integrand T γ u s ω y

omit m in
theorem through_input {r s : ℝ≥0} (hrs : r ≤ s) (T : ℝ≥0) (γ : ℝ)
    (u : Paths.Field Ω) (ω : Ω) (y : ℝ) :
    through r (heatInput T γ u ω s y) = 0 := by
  rw [heatInput,Unified.Conv.integrand,map_smul,through_atom hrs,smul_zero]

omit m in
theorem noiseClock_eq {E : Type*} [NormedAddCommGroup E] (a : Index)
    (H : Ω → ℝ≥0 → ℝ → E) (T : ℝ≥0) (ω : Ω) :
    noiseClock a H T ω = Tail.clock a.val 0 T (fun s ω y => H ω s y) ω := by
  have he := amplitudeClock_eq a (fun s ω y => ‖H ω s y‖) 0 T ω
  simpa only [noiseClock,timeMeasure,amplitudeClock,Tail.clock,eNorm_norm] using he

theorem heat_clock [F.IsComplete P] [F.IsRightContinuous] {γ : ℝ}
    (hs : LocalSolution D γ μ X u) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, noiseClock a (heatInput T γ u) T ω < ∞ := by
  filter_upwards [Unified.Conv.stable_clock hs T] with ω hw
  rw [noiseClock_eq]
  exact lt_top_iff_ne_top.mpr hw

end Unified.Local16.Control
