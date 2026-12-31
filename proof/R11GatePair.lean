import R11GateRaw
import Unified.Local16.StrongDifference
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Group16Stop Unified.LinearInputs16 SHEUnified.R2 Unified.Physical27
open OrderChain.StabilityB.Bridge
open Unified.Theory10 Unified.Couple.Lip
open Unified.Local16.Strong (Fixed)
open SHEClosed.Actual (amplitude)
open scoped NNReal ENNReal Unified.Conv
namespace DS5.L08Gate
set_option maxHeartbeats 2500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {G : Filtration ℝ≥0 m} [G.IsComplete P] [G.IsRightContinuous] {γ : ℝ} {u v : Paths.Field Ω}


open Unified.Conv
open scoped InnerProductSpace
variable {M N : ℝ≥0 → Ω → Conv.Space}

theorem raw_walsh (W : WhiteNoise P G) (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    (hm : ∀ᵐ z ∂P, MemLp (slice (diff u v) z) 2 (Clock.spaceTime 1)) :
    ∃ (p : Tail.Pred G (rawDrive a γ u v))
        (f : ∀ᵐ z ∂P, Tail.clock 2 0 1 (rawDrive a γ u v) z ≠ ∞),
      Tail.Walsh W basis p f (Tail.walshMap basis W 1 (rawDrive a γ u v)) := by
  have fld : FieldL2 P G 1 (diff u v) :=
    ⟨Measurable.sub hv.coe_nnreal_real hu.coe_nnreal_real,hm⟩
  have hd := fld.drive_input (stableHeat none) (coeff_multiplier a hγ hl hu hv)
  rw [raw_drive a hγ hl] at hd
  exact ⟨hd.pred,hd.clock_two,Tail.walshMap_spec basis W hd.pred hd.clock_two⟩

/-- Common-noise subtraction for the two physical regularized amplitudes.
    Both individual convolutions use the original Walsh normalization. -/
theorem raw_of_pair (W : WhiteNoise P G) (a : Fixed 2) (hγ : 0 ≤ γ) (hl : γ ≤ 1)
    (hu : Paths.PredictableField G.predictable u)
    (hv : Paths.PredictableField G.predictable v)
    {pu : Tail.Pred G (integrand 1 1 (amplitude a.scheme γ u))}
    {pv : Tail.Pred G (integrand 1 1 (amplitude a.scheme γ v))}
    {fu : ∀ᵐ z ∂P, Tail.clock 2 0 1 (integrand 1 1 (amplitude a.scheme γ u)) z ≠ ∞}
    {fv : ∀ᵐ z ∂P, Tail.clock 2 0 1 (integrand 1 1 (amplitude a.scheme γ v)) z ≠ ∞}
    (ju : Tail.Walsh W basis pu fu N) (jv : Tail.Walsh W basis pv fv M)
    (I : Ω → ℝ × ℝ → ℝ)
    (low : ∀ᵐ z ∂P, ∀ᵐ x ∂Clock.spaceTime 1,
      (u x.1.toNNReal z x.2 : ℝ) = I z x + N 1 z x)
    (high : ∀ᵐ z ∂P, ∀ᵐ x ∂Clock.spaceTime 1,
      (v x.1.toNNReal z x.2 : ℝ) = I z x + rawHeat a.ξ γ v z x + M 1 z x) :
    RawWhite W a γ u v := by
  have he : ∀ᵐ z ∂P, ∀ᵐ x ∂Clock.spaceTime 1,
      slice (diff u v) z x = rawHeat a.ξ γ v z x + (M 1 z - N 1 z : Conv.Space) x := by
    filter_upwards [low,high] with z l h
    have e := (Lp.coeFn_sub (M 1 z) (N 1 z)).filter_mono (ae_mono (time_le 1))
    filter_upwards [e,l,h] with x hx lx h₀
    simp only [slice,diff,hx,Pi.sub_apply,lx,h₀]
    ring
  have hm : ∀ᵐ z ∂P, MemLp (slice (diff u v) z) 2 (Clock.spaceTime 1) := by
    filter_upwards [he] with z hz
    apply (memLp_congr_ae hz).mpr
    exact ((Lp.memLp (rawHeat a.ξ γ v z)).add (Lp.memLp (M 1 z - N 1 z))).mono_measure (time_le 1)
  obtain ⟨p,f,j⟩ := raw_walsh W a hγ hl hu hv hm
  let L := Tail.walshMap basis W 1 (rawDrive a γ u v)
  have eq (i : indices) : ∀ᵐ z ∂P, inner ℝ (basis i) (M 1 z - N 1 z) =
      inner ℝ (basis i) (L 1 z) := by
    obtain ⟨p₁,f₁,h₁⟩ := jv.scalarize (basis i)
    obtain ⟨p₂,f₂,h₂⟩ := ju.scalarize (basis i)
    obtain ⟨p₃,f₃,h₃⟩ := j.scalarize (basis i)
    have hx := Local16.Strong.walsh_local_sub W p₁ p₂ p₃ (by
      funext s z y
      by_cases hs : s ∈ Ioc (0:ℝ≥0) 1
      · simp only [Tail.window,ite_eq_left hs,rawDrive,ite_eq_left hs.1,
          integrand,Real.rpow_one,Pi.sub_apply,diff,sub_smul,inner_sub_right]
        rfl
      simp only [Pi.sub_apply,Tail.window,if_neg hs,inner_zero_right,sub_zero]) f₁ f₂ f₃ 1
    filter_upwards [h₁,h₂,h₃,hx] with z h1 h2 h3 hz
    unfold L
    rw [inner_sub_right,h1,h2,h3,hz,mul_sub]
  filter_upwards [ae_all_iff.mpr eq,he] with z hz h
  have e : M 1 z - N 1 z = L 1 z := by
    apply basis.repr.injective
    ext i
    rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
    exact hz i
  rw [e] at h
  exact h

#print axioms raw_walsh
#print axioms raw_of_pair
end DS5.L08Gate
