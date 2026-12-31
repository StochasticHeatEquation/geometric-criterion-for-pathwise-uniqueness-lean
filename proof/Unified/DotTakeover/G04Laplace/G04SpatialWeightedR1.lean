import Unified.DotTakeover.G04Laplace.G04ForwardZeroIntegralR3
open MeasureTheory Set Filter
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 600000
namespace G04.Dual.Grid

theorem lintegral_weighted_spatial {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    {P : Measure Ω} {M : Measure S} [SFinite P] [SFinite M] {B : Set Ω}
    (W : Ω → ℝ≥0∞) (G : S → ℝ≥0∞) (u : Ω × S → ℝ≥0∞)
    (hW : Measurable W) (hG : Measurable G) (hu : Measurable u)
    (hWf : ∀ ω, W ω ≠ ∞) (hGf : ∀ x, G x ≠ ∞) :
    (∫⁻ ω in B, W ω*(∫⁻ x, G x*u (ω,x) ∂M) ∂P) =
      ∫⁻ x, G x*(∫⁻ ω in B, W ω*u (ω,x) ∂P) ∂M := by
  let f (z : Ω × S) := G z.2*(W z.1*u z)
  have hf : Measurable f := (hG.comp measurable_snd).mul ((hW.comp measurable_fst).mul hu)
  have he (ω : Ω) : W ω*(∫⁻ x, G x*u (ω,x) ∂M) = ∫⁻ x, f (ω,x) ∂M := by
    rw [← lintegral_const_mul' _ _ (hWf ω)]
    apply lintegral_congr
    intro x
    change W ω*(G x*u (ω,x)) = G x*(W ω*u (ω,x))
    ac_rfl
  simp_rw [he]
  rw [lintegral_lintegral_swap (μ:=P.restrict B) (ν:=M) (f:=fun ω x => f (ω,x)) hf.aemeasurable]
  apply lintegral_congr
  intro x
  change (∫⁻ ω in B, G x*(W ω*u (ω,x)) ∂P) = G x*(∫⁻ ω in B, W ω*u (ω,x) ∂P)
  exact lintegral_const_mul' _ _ (hGf x)

end G04.Dual.Grid
#print axioms G04.Dual.Grid.lintegral_weighted_spatial
