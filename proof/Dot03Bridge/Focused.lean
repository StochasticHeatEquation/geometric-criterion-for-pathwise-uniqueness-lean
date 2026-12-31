import Dot03Bridge.Complete
import Unified.Local17.TimeChange
import Weighted.Scale

open MeasureTheory ProbabilityTheory Set Filter Topology TopologicalSpace
open Unified Unified.Tail Unified.Local18.Backward Unified.Local18.Backward.Pinned
open scoped NNReal ENNReal
noncomputable section
namespace Dot03Bridge

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F G : Filtration ℝ≥0 m} {X : Paths.Process Ω}
    {μ : FiniteMeasure ℝ} {H : ℝ≥0 → Ω → ℝ}
    {T : ℝ≥0} {q γ β k x d w : ℝ} {K : ℝ≥0∞}

open SheTheorem
open Unified.Local17.Zoom (changed)
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {α : ℝ} {B : ℝ → ℝ≥0∞}

/-- Concrete zoom, definitionally the focus and process of
Unified.Local17.GaussianPaths, using its focus_continuous formula. -/
def zoomState (T : ℝ≥0) (k x : ℝ) (ν : FiniteMeasure ℝ) : FiniteMeasure ℝ :=
  ((T:ℝ)^(-k-1/2)).toNNReal • ν.map (fun z => (z-x)/Real.sqrt T)

def zoomProcess (T : ℝ≥0) (k x : ℝ) (X : Paths.Process Ω) : Paths.Process Ω :=
  fun t ω => zoomState T k x (X (T*t) ω)

/-- Isolated deterministic heat scaling from Local17/HeatChange.lean. -/
private theorem heat_change (hT : 0 < T) {r : ℝ} (hr : 0 < r) (x y z : ℝ) :
    heatKernel r (y-(z-x)/Real.sqrt T) =
      Real.sqrt T * heatKernel ((T:ℝ)*r) (x+Real.sqrt T*y-z) := by
  have ht := NNReal.coe_pos.mpr hT
  have hs := Real.sqrt_pos.mpr ht
  rw [show x+Real.sqrt T*y-z = Real.sqrt T*(y-(z-x)/Real.sqrt T) by field_simp; ring,
    SHEClosed.Weighted.scale_heat ht hr,mul_div_cancel₀ _ hs.ne']

theorem zoom_evolve (hT : 0 < T) {r : ℝ} (hr : 0 < r) (k x y : ℝ) (μ : FiniteMeasure ℝ) :
    HeatStart.evolve (zoomState T k x μ) r y =
      (T:ℝ)^(-k) * HeatStart.evolve μ ((T:ℝ)*r) (x+Real.sqrt T*y) := by
  have ht := NNReal.coe_pos.mpr hT
  change (∫ z, heatKernel r (y-z) ∂(ENNReal.ofReal ((T:ℝ)^(-k-1/2)) •
    (μ : Measure ℝ).map (fun z => (z-x)/Real.sqrt T))) = _
  rw [integral_smul_measure,ENNReal.toReal_ofReal (by positivity),smul_eq_mul,
    integral_map (f:=fun z => heatKernel r (y-z))
      (φ:=fun z => (z-x)/Real.sqrt T) (by fun_prop)
      (((continuous_heatKernel hr).comp (continuous_const.sub continuous_id)).aestronglyMeasurable)]
  simp_rw [heat_change hT hr x y,integral_const_mul]
  rw [← mul_assoc]
  conv_lhs => arg 1; rw [Real.sqrt_eq_rpow,← Real.rpow_add ht,sub_add_cancel]
  rfl


/-- Unit clock at the central pole. Extend the unit process by its terminal
value after one. Its initial value is recovered from the physical initial law. -/
def UnitClock (P : Measure Ω) (G : Filtration ℝ≥0 m) (Y : Paths.Process Ω)
    (ν : FiniteMeasure ℝ) (α γ : ℝ) (B : ℝ → ℝ≥0∞) : Prop :=
  ∃ H : ℝ≥0 → Ω → ℝ, Martingale H G P ∧
    (∀ᵐ ω ∂P, IsCadlag (fun r => H r ω)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun r => H r ω) (𝓝[<] 1) (𝓝 (H 1 ω))) ∧
    (∀ r : ℝ≥0, r < 1 → Pinned.back Y 1 0 r =ᵐ[P] H r) ∧
    (H 0 =ᵐ[P] fun _ => HeatStart.evolve ν 1 0) ∧
    ∀ r : ℝ≥0, r < 1 → ∀ q : ℝ, 1 ≤ q → q < α →
      P⁻[fun ω => maximum r 1 H ω ^ q | G r] ≤ᵐ[P]
        fun ω => B q * (1 + ENNReal.ofReal (Pinned.back Y 1 0 r ω) ^ (q*γ))

theorem clock_of_trace {Y : Paths.Process Ω} {ν : FiniteMeasure ℝ}
    {M : ℝ≥0 → Ω → ℝ} (tr : Trace P G ν Y 1 0 M)
    (hm : Martingale (Pinned.projection ν 0 M) G P)
    (hb : ∀ r : ℝ≥0, r < 1 → ∀ q : ℝ, 1 ≤ q → q < α →
      P⁻[fun ω => maximum r 1 (Pinned.projection ν 0 M) ω ^ q | G r] ≤ᵐ[P]
        fun ω => B q * (1 + ENNReal.ofReal (Pinned.back Y 1 0 r ω) ^ (q*γ))) :
    UnitClock P G Y ν α γ B := by
  obtain ⟨he,hc,hp⟩ := Pinned.version tr
  refine ⟨_,hm,ae_of_all _ hc,hp.mono fun _ h => h.1,he,?_,hb⟩
  filter_upwards [tr.zero] with ω hw
  simp only [Pinned.projection,hw,add_zero]

def FocusedClock (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω)
    (μ : FiniteMeasure ℝ) (k α γ : ℝ) (B : ℝ → ℝ≥0∞) : Prop :=
  ∀ (T : ℝ≥0) (ht : 0 < T) (x : ℝ),
    UnitClock P (changed F ht) (zoomProcess T k x X) (zoomState T k x μ) α γ B

theorem of_focused (source : FocusedClock P F X μ k α γ B)
    (hq : 1 < q) (hqa : q < α) : Source P F X k q γ (B q) := by
  intro T ht x
  let Y := zoomProcess T k x X
  obtain ⟨H,hm,hc,hl,he,_,hb⟩ := source T ht x
  refine ⟨changed F ht,H,inferInstance,inferInstance,?_,?_,hm,?_⟩
  · change F (T*1) ≤ F T
    rw [mul_one]
  · refine ⟨fun t => (hm.stronglyAdapted t).measurable,hc,hl,?_⟩
    intro r hr
    filter_upwards [he _ hr] with ω hw
    have hpos := NNReal.coe_pos.mpr ht
    have hlag : 0 < (1:ℝ)-r := sub_pos.mpr (by exact_mod_cast hr)
    have eq : Pinned.back Y 1 0 r ω = (T:ℝ)^(-k) * Pinned.back X T x (T*r) ω := by
      simpa only [Y,Pinned.back,zoomProcess,NNReal.coe_one,NNReal.coe_mul,mul_sub,mul_one,
        mul_zero,add_zero] using zoom_evolve ht hlag k x 0 (X (T*r) ω)
    have hv : Pinned.back Y 1 0 r ω = H r ω := hw
    rw [← hv,eq,Real.rpow_neg hpos.le,← mul_assoc,mul_inv_cancel₀
      (Real.rpow_pos_of_pos hpos k).ne',one_mul]
  · intro r hr
    filter_upwards [he _ hr,hb r hr q hq.le hqa] with ω he' hb'
    have hp : 0 ≤ Pinned.back (zoomProcess T k x X) 1 0 r ω := HeatStart.nonneg _ _ _
    rw [← he',Real.eNorm_of_nonneg hp]
    exact hb'

theorem bridge_of_unit
    (ha : Adapted F X) (hi : ∀ᵐ ω ∂P, X 0 ω = μ)
    (path : ∀ T : ℝ≥0, 0 < T → ∀ x, HeatPath P X T x)
    (source : FocusedClock P F X μ k α γ B)
    (hal : 1 < α) (hg : 1 / α ≤ γ) (hg' : γ < 1)
    (hf : ∀ q : ℝ, 1 < q → q < α → B q ≠ ∞)
    (ht : 0 < T) (hb : β ∈ Ioo (0:ℝ) 1) :
    let p := (1+α)/2
    let c := rate β ((B p).toReal^(1/p))
    0 < c ∧
    Measurable[(F T).prod (borel ℝ)] (Function.uncurry (finish X ht)) ∧
    (∀ᵐ ω ∂P, (X T ω).toMeasure = volume.withDensity (rho X ht ω)) ∧
    ∀ x : ℝ, let w := HeatStart.evolve μ T x; (∀ᵐ ω ∂P, Tendsto (fun s => Pinned.back X T x s ω) (𝓝[<] T) (𝓝 (finish X ht ω x))) ∧
      MeasurableSet[F T] (dropEvent X ht x (β*w)) ∧
      P.real (dropEvent X ht x (β*w)) ≤
        2 * Real.exp (-c * (w/(T:ℝ)^k)^(1-γ)) := by
  have hq : 1 < (1+α)/2 := by linarith
  have hqa : (1+α)/2 < α := by linarith
  exact Dot03Bridge.bridge_descent ha hi path (of_focused source hq hqa)
    hq ⟨(div_pos zero_lt_one (zero_lt_one.trans hal)).trans_le hg,hg'⟩ (hf _ hq hqa) ht hb


end Dot03Bridge
#check Dot03Bridge.UnitClock
#check Dot03Bridge.bridge_of_unit
#print axioms Dot03Bridge.clock_of_trace
#print axioms Dot03Bridge.of_focused
#print axioms Dot03Bridge.bridge_of_unit
