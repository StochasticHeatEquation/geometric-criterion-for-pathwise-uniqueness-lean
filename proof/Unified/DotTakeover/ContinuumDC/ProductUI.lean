import Unified.DotTakeover.ContinuumDC.MeanUI
import Unified.DotTakeover.ContinuumDC.Downstream

/-! Stronger than the Fatou passage in V8. The constant lower-state test
and the actual heat mean show uniform integrability even of the unbounded
ordered products, with no uniform moment hypothesis on the lattice. -/

noncomputable section
open MeasureTheory Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Theory12.ContinuumDC

open Local16 (SchemePath)
open Local16.Strong (Fixed)
open Local16.ClockRoot (Driver)

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {a γ : ℝ} {d : Driver P F a} {b : Fixed a}
    {μ ν : State} {X Y : Paths.Process Ω} {u w : Paths.Field Ω}
    {v : ℝ≥0}

open Local18.Focus (variationState)

open Unified.Laplace30.DualOrder.Pass (Common)
open Theory12.DC30 (JumpFamily)
variable {x y : Layers Ω}

def productAt (x y : Layers Ω)
    (g : ℝ →ᵇ ℝ) (ψ : State →ᵇ ℝ) (k : ℕ) (ω : Ω) : ℝ :=
  value g ψ (layer x k ω,layer y k ω)

omit [IsProbabilityMeasure P] in
theorem product_read (h : MeshFacts P ν v (X v) (Y v) x y) (hv : 0 < v)
    (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) (ψ : State →ᵇ ℝ)
    (hψ : ∀ η, 0 ≤ ψ η) (hd : decrease ψ) (k : ℕ) :
    Integrable (productAt x y g ψ k) P ∧ 0 ≤ᵐ[P] productAt x y g ψ k ∧
    (∫ ω, productAt x y g ψ k ω ∂P) ≤
      factor (k+2) v ν g * ∫ ω, ψ (layer y k ω) ∂P :=
  finite_read (Nat.succ_pos (k+1)) (NNReal.coe_pos.mpr hv) ν
    (h.mx k) (h.my k) (h.hy k) (h.ho k) (h.finite k) g hg ψ hψ hd

theorem scaled_ui (h : MeshFacts P ν v (X v) (Y v) x y)
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v)
    (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) {C : ℝ} (hC : 0 ≤ C) :
    UniformIntegrable (productAt x y g (BoundedContinuousFunction.const State C)) 1 P := by
  let c := BoundedContinuousFunction.const State C
  have hr := product_read h hv g hg c (fun _ => hC) (fun _ _ _ => le_rfl)
  have hh := h.joint (value g c) (value_continuous g c)
  have eq : (fun ω => Laplace30.obs g (variationState (X v ω) (Y v ω))) =ᵐ[P]
      (fun ω => increment g (X v ω) (Y v ω)) := by
    filter_upwards [order_pair hx hy] with ω hw
    have e := integral_add_measure
      (g.integrable (variationState (X v ω) (Y v ω)).toMeasure)
      (g.integrable (Y v ω).toMeasure)
    rw [← Local18.ordered_sum (hw v)] at e
    exact eq_sub_iff_add_eq.mpr e.symm
  obtain ⟨hi,he⟩ := ordered_mean hx hy hv g hg
  have hu := hi.congr eq
  have hl := ((factor_limit ν.toMeasure (NNReal.coe_pos.mpr hv) g).comp
    (tendsto_add_atTop_nat 2)).mul_const C
  have hd : Tendsto (fun k => factor (k+2) v ν g * C) atTop
      (𝓝 (∫ ω, increment g (X v ω) (Y v ω) * C ∂P)) := by
    rw [integral_mul_const, ← integral_congr_ae eq, he]
    exact hl
  refine mean_ui (H:=productAt x y g c) (K:=fun ω => increment g (X v ω) (Y v ω) * C)
    (fun k => (hr k).1) (hu.mul_const C) (fun k => (hr k).2.1) hh ?_ hd
  intro k
  simpa only [c, BoundedContinuousFunction.const_apply,integral_const,probReal_univ,
    one_smul] using (hr k).2.2

theorem ui_of_mesh (h : MeshFacts P ν v (X v) (Y v) x y)
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v)
    (g : ℝ →ᵇ ℝ) (hg : ∀ z, 0 ≤ g z) (ψ : State →ᵇ ℝ)
    (hψ : ∀ η, 0 ≤ ψ η) (hd : decrease ψ) :
    UniformIntegrable (productAt x y g ψ) 1 P ∧
    Tendsto (fun k => ∫ ω, productAt x y g ψ k ω ∂P) atTop
      (𝓝 (∫ ω, increment g (X v ω) (Y v ω) * ψ (Y v ω) ∂P)) := by
  have hbound := scaled_ui h hx hy hv g hg (norm_nonneg ψ)
  have hi (k : ℕ) := (product_read h hv g hg ψ hψ hd k).1.aestronglyMeasurable
  let c := BoundedContinuousFunction.const State ‖ψ‖
  have hb (k : ℕ) : ∀ᵐ ω ∂P, ‖productAt x y g ψ k ω‖ ≤
      ‖productAt x y g c k ω‖ := by
    refine ae_of_all _ fun ω => ?_
    simp only [productAt, value, norm_mul, c, BoundedContinuousFunction.const_apply, norm_norm]
    exact mul_le_mul_of_nonneg_left (ψ.norm_coe_le_norm _) (norm_nonneg _)
  have hui : UniformIntegrable (productAt x y g ψ) 1 P := by
    constructor
    · exact hbound.unifIntegrable.ae_mono hi fun k =>
        (hb k).mono fun _ hw => eNorm_le_iff_norm_le.mpr hw
    · exact lt_of_le_of_lt (iSup_mono fun k => eLpNorm_mono_ae (hi k) (hb k))
        hbound.iSup_eLpNorm_lt
  have ht := h.joint (value g ψ) (value_continuous g ψ)
  have hk := hui.memLp_of_tendstoInMeasure ht one_ne_zero
  exact ⟨hui, tendsto_integral_of_L1' _ (Eventually.of_forall fun k =>
    (hui.memLp one_ne_zero k).integrable le_rfl)
    (tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top hi hk
      hui.unifIntegrable ht)⟩

/-- A simultaneous family of genuine finite solutions on the input of
X and Y. It works for every pair of tests at the specified terminal time. -/
theorem ordered_product_ui
    (hx : SchemePath d b.scheme γ (μ+ν) X u)
    (hy : SchemePath d b.scheme γ μ Y w) (hv : 0 < v) :
    ∃ B : JumpFamily Bool Ω, Common d b (admissible hx) (starts μ ν) B ∧
      MeshFacts P ν v (X v) (Y v) (levels B true v) (levels B false v) ∧
      ∀ (g : ℝ →ᵇ ℝ), (∀ z, 0 ≤ g z) → ∀ (ψ : State →ᵇ ℝ),
        (∀ η, 0 ≤ ψ η) → decrease ψ →
        UniformIntegrable (productAt (levels B true v) (levels B false v) g ψ) 1 P ∧
        Tendsto (fun k => ∫ ω,
          productAt (levels B true v) (levels B false v) g ψ k ω ∂P) atTop
            (𝓝 (∫ ω, increment g (X v ω) (Y v ω) * ψ (Y v ω) ∂P)) := by
  obtain ⟨B,c,h⟩ := actual_pair hx hy hv
  exact ⟨B,c,h,ui_of_mesh h hx hy hv⟩

end Unified.Theory12.ContinuumDC
