import Unified.DotTakeover.ContinuumDC.Cell
import Unified.DotTakeover.ContinuumDC.Vitali

/-! The finite comparison is written with a nonnegative integral. Its
finiteness follows from the comparison itself. No uniform bound or moment
of the upper solution is needed as an extra hypothesis. -/

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {n : ℕ} {v : ℝ}

def finiteHeat (v : ℝ) (r f : Vector n) : ℝ :=
  ∑ i, r i * (semigroup n v *ᵥ f) i

def FiniteComparison (P : Measure Ω) (v : ℝ) (r : Vector n)
    (x y : Ω → Vector n) : Prop :=
  ∀ f : Vector n, (∀ i, 0 ≤ f i) → (∃ C, ∀ i, ‖f i‖ ≤ C) →
  ∀ φ : Vector n → ℝ, Measurable φ → (∀ t, 0 ≤ φ t) →
    (∃ C, ∀ t, ‖φ t‖ ≤ C) → Antitone φ →
  (∫⁻ ω, ENNReal.ofReal (pair n f (x ω) (y ω) * φ (y ω)) ∂P) ≤
    ENNReal.ofReal (finiteHeat v r f * ∫ ω, φ (y ω) ∂P)

theorem of_finite_expectation {x y : Ω → Vector n} {r : Vector n}
    (ho : ∀ᵐ ω ∂P, y ω ≤ x ω)
    (h : ∀ f : Vector n, (∀ i, 0 ≤ f i) → (∃ C, ∀ i, ‖f i‖ ≤ C) →
      ∀ φ : Vector n → ℝ, Measurable φ → (∀ t, 0 ≤ φ t) →
        (∃ C, ∀ t, ‖φ t‖ ≤ C) → Antitone φ →
      Integrable (fun ω => pair n f (x ω) (y ω) * φ (y ω)) P ∧
      (∫ ω, pair n f (x ω) (y ω) * φ (y ω) ∂P) ≤
        finiteHeat v r f * ∫ ω, φ (y ω) ∂P) : FiniteComparison P v r x y := by
  intro f hf bf φ hm hn hb hd
  obtain ⟨hi,hle⟩ := h f hf bf φ hm hn hb hd
  rw [← ofReal_integral_eq_lintegral_ofReal hi
    (ho.mono fun ω hw => mul_nonneg (pair_nonneg hf hw) (hn _))]
  exact ENNReal.ofReal_le_ofReal hle

def value (g : ℝ →ᵇ ℝ) (ψ : State →ᵇ ℝ) (z : State × State) :=
  increment g z.1 z.2 * ψ z.2

theorem value_continuous (g : ℝ →ᵇ ℝ) (ψ : State →ᵇ ℝ) :
    Continuous (value g ψ) :=
  (increment_continuous g continuous_fst continuous_snd).mul
    (ψ.continuous.comp continuous_snd)

set_option maxHeartbeats 600000 in
theorem finite_read (hn : 0 < n) (hv : 0 < v) (ν : State)
    {x y : Ω → Vector n} (mx : Measurable x) (my : Measurable y)
    (hy : ∀ᵐ ω ∂P, ∀ i, 0 ≤ y ω i) (ho : ∀ᵐ ω ∂P, y ω ≤ x ω)
    (hf : FiniteComparison P v (mass n ν) x y)
    (g : ℝ →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) (ψ : State →ᵇ ℝ)
    (hψ : ∀ μ, 0 ≤ ψ μ) (hd : decrease ψ) :
    let H := fun ω => value g ψ (cellMeasure hn (x ω), cellMeasure hn (y ω))
    Integrable H P ∧ 0 ≤ᵐ[P] H ∧
    (∫ ω, H ω ∂P) ≤ factor n v ν g * ∫ ω, ψ (cellMeasure hn (y ω)) ∂P := by
  let H := fun ω => value g ψ (cellMeasure hn (x ω), cellMeasure hn (y ω))
  have eq : (fun ω => pair n (average n g) (x ω) (y ω) * ψ (cellMeasure hn (y ω))) =ᵐ[P] H := by
    filter_upwards [hy,ho] with ω h1 h2
    rw [pair_eq hn g (fun i => (h1 i).trans (h2 i)) h1]
    rfl
  have pos : 0 ≤ᵐ[P] H := by
    filter_upwards [ho,eq] with ω hle e
    rw [← e]
    exact mul_nonneg (pair_nonneg (average_nonneg n hg) hle) (hψ _)
  obtain ⟨mφ,bφ,dφ⟩ := cellMeasure_test hn ψ hd
  have hm : AEStronglyMeasurable H P := by
    have mp : Measurable (fun ω => pair n (average n g) (x ω) (y ω)) := by
      unfold pair
      fun_prop
    exact (mp.mul (mφ.comp my)).aestronglyMeasurable.congr eq
  have hb := hf (average n g) (average_nonneg n hg) ⟨_,average_bounded hn g⟩
    (fun t => ψ (cellMeasure hn t))
    mφ (fun _ => hψ _) ⟨_,bφ⟩ dφ
  have hbound : (∫⁻ ω, ENNReal.ofReal (H ω) ∂P) ≤
      ENNReal.ofReal (factor n v ν g * ∫ ω, ψ (cellMeasure hn (y ω)) ∂P) :=
    (lintegral_congr_ae (eq.symm.mono fun _ h => congrArg ENNReal.ofReal h)).trans_le hb
  have hi : Integrable H P := ⟨hm, (hasFiniteIntegral_iff_ofReal pos).mpr
    (hbound.trans_lt ENNReal.ofReal_lt_top)⟩
  have hp : 0 ≤ factor n v ν g := by
    rw [factor_integral ν.toMeasure hn hv]
    exact integral_nonneg fun y => integral_nonneg fun z =>
      mul_nonneg (density_nonneg _ _ hv.le z y) (hg z)
  rw [← ofReal_integral_eq_lintegral_ofReal hi pos] at hbound
  exact ⟨hi,pos,(ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hp (integral_nonneg fun _ => hψ _))).mp hbound⟩

abbrev Layers (Ω : Type*) := (k : ℕ) → Ω → Vector (k+2)

def layer (x : Layers Ω) (k : ℕ) (ω : Ω) := cellMeasure (Nat.succ_pos (k+1)) (x k ω)

/-- Continuous real observations of the joint weak topology, including
observations which couple the two measures. -/
def JointLimit (P : Measure Ω) (x y : Layers Ω) (X Y : Ω → State) : Prop :=
  ∀ θ : State × State → ℝ, Continuous θ →
    TendstoInMeasure P (fun k ω => θ (layer x k ω, layer y k ω)) atTop
      (fun ω => θ (X ω,Y ω))

variable [IsProbabilityMeasure P]

set_option maxHeartbeats 600000 in
theorem continuum_limit (ν : State) (hv : 0 < v)
    {x y : Layers Ω} {X Y : Ω → State}
    (mx : ∀ k, Measurable (x k)) (my : ∀ k, Measurable (y k))
    (hy : ∀ k, ∀ᵐ ω ∂P, ∀ i, 0 ≤ y k ω i) (ho : ∀ k, ∀ᵐ ω ∂P, y k ω ≤ x k ω)
    (hf : ∀ k, FiniteComparison P v (mass (k+2) ν) (x k) (y k))
    (hl : JointLimit P x y X Y)
    (g : ℝ →ᵇ ℝ) (hg : ∀ x, 0 ≤ g x) (ψ : State →ᵇ ℝ)
    (hψ : ∀ μ, 0 ≤ ψ μ) (hd : decrease ψ) :
    Integrable (fun ω => ψ (Y ω)) P ∧
    Integrable (fun ω => increment g (X ω) (Y ω) * ψ (Y ω)) P ∧
    (∫ ω, increment g (X ω) (Y ω) * ψ (Y ω) ∂P) ≤
      (∫ z, ∫ w, heatKernel v (w-z) * g w ∂volume ∂ν.toMeasure) * ∫ ω, ψ (Y ω) ∂P := by
  have hr (k : ℕ) := finite_read (Nat.succ_pos (k+1)) hv ν
    (mx k) (my k) (hy k) (ho k) (hf k) g hg ψ hψ hd
  exact pass_limit (P := P) (V := fun k ω => ψ (layer y k ω)) (Z := fun ω => ψ (Y ω))
    (H := fun k ω => value g ψ (layer x k ω,layer y k ω))
    (K := fun ω => value g ψ (X ω,Y ω)) (C := ‖ψ‖)
    (D := fun k => factor (k+2) v ν g)
    (fun k => (((cellMeasure_test (Nat.succ_pos (k+1)) ψ hd).1.comp
      (my k)).aestronglyMeasurable))
    (fun _ _ => ψ.norm_coe_le_norm _)
    (hl (fun z => ψ z.2) (ψ.continuous.comp continuous_snd))
    (hl (value g ψ) (value_continuous g ψ)) (fun k => (hr k).1) (fun k => (hr k).2.1)
    ((factor_limit ν.toMeasure hv g).comp (tendsto_add_atTop_nat 2)) (fun k => (hr k).2.2)

end Unified.Theory12.ContinuumDC
