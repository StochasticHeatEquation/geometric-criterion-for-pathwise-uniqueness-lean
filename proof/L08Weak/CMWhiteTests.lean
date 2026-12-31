import L08Weak.CMFieldCore

/-! Read the Gaussian mass and terminal tests from the signed weak equation. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal RealInnerProductSpace Unified.Theory15.AfterCut Unified.Conv
namespace DotCM.Mix
open Unified.Theory15.AfterCut SHEUnified.Group11

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {α : Stable.Index}
open DotCMCompact.SignedMild Unified.Mild Unified.Gaussian Unified.Stable
open scoped BoundedContinuousFunction
variable {q γ a : ℝ} {S : Kernel Ω Source.Z} {X : Paths.Process Ω} {u : Paths.Field Ω}
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {D : MarkedPRM α P F}

theorem signed_scalar {ι : Type*} {β : HilbertBasis ι ℝ ℝ}
    {p : Tail.Pred F H} {hf : ∀ᵐ ω ∂P, Tail.clock 2 0 1 H ω ≠ ∞}
    {J : ℝ≥0 → Ω → ℝ} (j : Tail.Walsh W β p hf J) :
    ∀ᵐ ω ∂P, ∀ t, J t ω = (white_window W p hf).noise t (fun _ => 1) ω := by
  have h := j.scalarize (1:ℝ)
  have he : (fun t ω y => ⟪(1:ℝ),Tail.window 0 1 H t ω y⟫) =
      testedCoeff (Tail.window 0 1 H) (fun _ => 1) := by
    funext t ω y
    simp [testedCoeff]
  rw [he] at h
  obtain ⟨_,_,hr⟩ := h
  have good : Good (fun _ => 1) := ⟨measurable_const,1,fun _ => by simp⟩
  filter_upwards [hr] with ω hw t
  simpa only [WhiteInput.noise,dite_eq_left good,Real.inner_apply,one_mul,mul_one] using hw t

theorem signed_prefix (d : FieldCore P F 2 γ X u H)
    (hs : FiniteCharge P S q)
    (hw : WeakWhiteSigned (white_window W d.coeff d.clock) X 0 (finiteVersion S))
    (hi : ∀ᵐ ω ∂P, pathEnergy H 1 ω ≠ ∞) :
    Source.Prefix S P X 1 ((Source.WhiteData.through W d.coeff hi).noise 1) := by
  intro t ht φ hφ
  let h := white_window W d.coeff d.clock
  obtain ⟨B,hB⟩ := hφ.2.exists_bound_of_continuous hφ.1.continuous
  have hp : Good (fun z => φ z.2) :=
    ⟨hφ.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
  have he : (Source.WhiteData.through W d.coeff hi).noise 1 (block 0 t φ) =
      h.noise 1 (block 0 t φ) := rfl
  filter_upwards [d.cadlag,hw φ hφ,version_eq hs,h.noise_block (s:=0) (show (0:ℝ≥0) ≤ t from bot_le) ht hφ]
    with ω hc hω hv hn
  have ha := hω t ht
  change pair (X t ω) φ - pair 0 φ = _ + h.noise t (fun z => φ z.2) ω + _ at ha
  simp only [Pi.sub_apply,h.noise_initial hp,Pi.zero_apply,sub_zero] at hn
  rw [sourceTest,hv] at ha
  have hz : drift (0 : Paths.Process Ω) φ ω = 0 := by
    ext
    simp [drift,pair]
  have hz' : pair 0 φ = 0 := by simp [pair]
  simp only [hz,hz',Pi.zero_apply,sub_zero,add_assoc] at ha
  exact ⟨drift_integrable hc hφ t,by rw [Source.forced,he,hn]; exact ha⟩

end DotCM.Mix
#check @DotCM.Mix.signed_scalar
#print axioms DotCM.Mix.signed_scalar
#check @DotCM.Mix.signed_prefix
#print axioms DotCM.Mix.signed_prefix
