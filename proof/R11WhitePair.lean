import R11WhiteOrder

/-! A physical-time counterpart of the L09 unit-box argument, for
arbitrary deterministic horizons and any nonnegative scalar source.
The box lemma alone would not give simultaneous order on whole paths. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16.Strong (Fixed amplitude_lip)
open SHEClosed.Actual (amplitude amplitude_pred)
open DS5.Gauss (rect)
open scoped NNReal ENNReal Unified.Conv
namespace DotCM.Order43
set_option maxHeartbeats 2400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous]
    {γ : ℝ} {u v : Paths.Field Ω} {T : ℝ≥0} {M N : ℝ≥0 → Ω → Conv.Space}

open Unified.Conv
open scoped InnerProductSpace

theorem white_pair (W : WhiteNoise P G) (a : Fixed 2) (hg : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u) (hv : Paths.PredictableField G.predictable v)
    {ρ : Ω → ℝ × ℝ → ℝ} (src : ScalarData P G T none ρ)
    (ho : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, 0 ≤ ρ ω p)
    {pu : Tail.Pred G (integrand T 1 (amplitude a.scheme γ u))}
    {pv : Tail.Pred G (integrand T 1 (amplitude a.scheme γ v))}
    {fu : ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T 1 (amplitude a.scheme γ u)) ω ≠ ∞}
    {fv : ∀ᵐ ω ∂P, Tail.clock 2 0 T (integrand T 1 (amplitude a.scheme γ v)) ω ≠ ∞}
    (ju : Tail.Walsh W basis pu fu N) (jv : Tail.Walsh W basis pv fv M)
    (I : Ω → ℝ × ℝ → ℝ)
    (lo : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      (u p.1.toNNReal ω p.2 : ℝ) = I ω p + N T ω p)
    (hi : ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T,
      (v p.1.toNNReal ω p.2 : ℝ) = I ω p +
        Group16Stop.source (stableHeat none) T (spatialDomain none)
          (asSource T ρ (DS5.L08Gate.zeroAtoms G) ω) p + M T ω p) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime T, u p.1.toNNReal ω p.2 ≤ v p.1.toNNReal ω p.2 := by
  let S := fun ω => Group16Stop.source (stableHeat none) T (spatialDomain none)
    (asSource T ρ (DS5.L08Gate.zeroAtoms G) ω)
  have he : ∀ᵐ ω ∂P, ∀ᵐ x ∂Clock.spaceTime T,
      slice (DS5.L08Gate.diff u v) ω x = S ω x + (M T ω - N T ω : Conv.Space) x := by
    filter_upwards [lo,hi] with ω l h
    have e := (Lp.coeFn_sub (M T ω) (N T ω)).filter_mono (ae_mono (time_le T))
    filter_upwards [e,l,h] with x hx lx rx
    simp only [S,slice,DS5.L08Gate.diff,hx,Pi.sub_apply,lx,rx]
    ring
  have fld : FieldL2 P G T (DS5.L08Gate.diff u v) := by
    refine ⟨Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real,?_⟩
    filter_upwards [he] with ω h
    apply (memLp_congr_ae h).mpr
    exact ((Lp.memLp (S ω)).add (Lp.memLp (M T ω - N T ω))).mono_measure (time_le T)
  have hd := fld.drive_input (stableHeat none) (DS5.L08Gate.coeff_multiplier a hg hl hu hv)
  let H := drive (stableHeat none) T (DS5.L08Gate.coeff a γ u v) (DS5.L08Gate.diff u v)
  let J := Tail.walshMap basis W T H
  have j := Tail.walshMap_spec basis W hd.pred hd.clock_two
  have eq (i : indices) : ∀ᵐ ω ∂P, inner ℝ (basis i) (M T ω - N T ω) =
      inner ℝ (basis i) (J T ω) := by
    obtain ⟨p₁,f₁,h₁⟩ := jv.scalarize (basis i)
    obtain ⟨p₂,f₂,h₂⟩ := ju.scalarize (basis i)
    obtain ⟨p₃,f₃,h₃⟩ := j.scalarize (basis i)
    have hx := Local16.Strong.walsh_local_sub W p₁ p₂ p₃ (by
      funext s z y
      by_cases hs : s ∈ Ioc (0:ℝ≥0) T
      · simp only [Tail.window,ite_eq_left hs,drive,ite_eq_left hs.1,
          DS5.L08Gate.coeff_mul a hg hl,integrand,Real.rpow_one,
          Pi.sub_apply]
        simp only [DS5.L08Gate.diff,sub_smul,inner_sub_right]
        <;> rfl
      simp only [Pi.sub_apply,Tail.window,if_neg hs,inner_zero_right,sub_zero]) f₁ f₂ f₃ T
    filter_upwards [h₁,h₂,h₃,hx] with ω h1 h2 h3 hz
    unfold J H
    rw [inner_sub_right,h1,h2,h3,hz,mul_sub]
  apply white_positive W a hg hl hu hv src ho
  refine ⟨fld,?_⟩
  filter_upwards [ae_all_iff.mpr eq,he] with ω h k
  have e : M T ω - N T ω = J T ω := by
    apply basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    exact h i
  rw [e] at k
  have h₀ : Group16Stop.initial (stableHeat none) T (spatialDomain none) 0 = 0 := by
    simp [Group16Stop.initial]
  filter_upwards [k.filter_mono (ae_mono (strip_le T (spatialDomain none)))] with p hp
  rw [h₀,hp]
  simp [Group16Stop.value,Group16Stop.drift,slice,S,J,H,Group16Stop.white]

end DotCM.Order43
