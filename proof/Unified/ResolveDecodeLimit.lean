import Unified.ResolveProbe
import Mathlib.Probability.Kernel.CondDistrib

/-! Conditional bounded convergence for real sequences. Only the sequence
and its limit are disintegrated, so the original sample space is arbitrary. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Unified.Resolve.Decode

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ξ : Ω → State}

theorem cond_limit (hx : Measurable ξ)
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {b : ℝ}
    (hy : ∀ n, Measurable (Y n)) (hz : Measurable Z)
    (hb : ∀ n ω, ‖Y n ω‖ ≤ b) (hi : Integrable Z P)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω))) :
    ∀ᵐ ω ∂P, Tendsto (fun n => P[Y n | MeasurableSpace.comap ξ inferInstance] ω)
      atTop (𝓝 (P[Z | MeasurableSpace.comap ξ inferInstance] ω)) := by
  let W : Ω → ((ℕ → ℝ) × ℝ) := fun ω => (fun n => Y n ω, Z ω)
  have hw : Measurable W := (measurable_pi_iff.mpr hy).prodMk hz
  let good : ((ℕ → ℝ) × ℝ) → Prop := fun p =>
    (∀ n, ‖p.1 n‖ ≤ b) ∧ Tendsto p.1 atTop (𝓝 p.2)
  have hg : MeasurableSet {p | good p} := by
    have h₁ : MeasurableSet {p : ((ℕ → ℝ) × ℝ) | ∀ n, ‖p.1 n‖ ≤ b} := by
      rw [ofPred_forall]
      exact MeasurableSet.iInter fun n => measurableSet_le (by fun_prop) measurable_const
    have h₂ : MeasurableSet {p : ((ℕ → ℝ) × ℝ) | Tendsto p.1 atTop (𝓝 p.2)} := by
      have he : {p : ((ℕ → ℝ) × ℝ) | Tendsto p.1 atTop (𝓝 p.2)} = {p : ((ℕ → ℝ) × ℝ) | Tendsto (fun n => p.1 n - p.2) atTop (𝓝 0)} := by
        ext p
        exact tendsto_sub_nhds_zero_iff.symm
      rw [he]
      exact measurableSet_tendsto _ (f:=fun n (p : ((ℕ → ℝ) × ℝ)) => p.1 n - p.2) (fun n => by fun_prop)
    exact h₁.inter h₂
  have ha : ∀ᵐ ω ∂P, ∀ᵐ p ∂condDistrib W ξ P (ξ ω), good p := by
    refine ae_of_ae_map (p:=fun y => ∀ᵐ p ∂condDistrib W ξ P y, good p) hx.aemeasurable ?_
    rw [← Measure.ae_comp_iff hg,condDistrib_comp_map hx.aemeasurable hw.aemeasurable,
      ae_map_iff hw.aemeasurable hg]
    filter_upwards [ht] with ω hω using ⟨fun n => hb n ω,hω⟩
  have he (n : ℕ) : P[Y n | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
      (fun ω => ∫ p, p.1 n ∂condDistrib W ξ P (ξ ω)) :=
    condExp_ae_eq_integral_condDistrib hx hw.aemeasurable
      ((measurable_pi_apply n).comp measurable_fst).stronglyMeasurable
      (Integrable.of_bound (hy n).aestronglyMeasurable b (ae_of_all _ (hb n)))
  have hf : P[Z | MeasurableSpace.comap ξ inferInstance] =ᵐ[P]
      (fun ω => ∫ p, p.2 ∂condDistrib W ξ P (ξ ω)) :=
    condExp_ae_eq_integral_condDistrib hx hw.aemeasurable measurable_snd.stronglyMeasurable hi
  filter_upwards [ae_all_iff.mpr he,hf,ha] with ω hω hω' hω''
  simp only [hω,hω']
  exact tendsto_integral_of_dominated_convergence (fun _ => b)
    (fun n => ((measurable_pi_apply n).comp measurable_fst).aestronglyMeasurable)
    (integrable_const _) (fun n => hω''.mono fun _ h => h.1 n) (hω''.mono fun _ h => h.2)

theorem readout (hx : Measurable ξ)
    {Y : ℕ → Ω → ℝ} {Z : Ω → ℝ} {b : ℝ} {D : ℕ → State → ℝ}
    (hy : ∀ n, Measurable (Y n)) (hz : Measurable Z)
    (hb : ∀ n ω, ‖Y n ω‖ ≤ b) (hZ : ∀ ω, Z ω ∈ Icc (0:ℝ) 1)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n => Y n ω) atTop (𝓝 (Z ω)))
    (hd : ∀ n, Measurable (D n)) (hi : ∀ n, Integrable (fun ω => D n (ξ ω)) P)
    (he : ∀ n (A : Set State), MeasurableSet A →
      (∫ ω in ξ ⁻¹' A, Y n ω ∂P) = ∫ ω in ξ ⁻¹' A, D n (ξ ω) ∂P) :
    (∀ᵐ ω ∂P, liminf (fun n => D n (ξ ω)) atTop ∈ Icc (0:ℝ) 1) ∧
      ∀ A : Set State, MeasurableSet A →
        (∫ ω in ξ ⁻¹' A, Z ω ∂P) = ∫ ω in ξ ⁻¹' A, liminf (fun n => D n (ξ ω)) atTop ∂P := by
  have hI : Integrable Z P := Integrable.of_bound hz.aestronglyMeasurable 1
    (ae_of_all _ fun ω => (Real.norm_of_nonneg (hZ ω).1).trans_le (hZ ω).2)
  have htlim := cond_limit hx hy hz hb hI ht
  let g := MeasurableSpace.comap ξ inferInstance
  have hg : g ≤ m := measurable_iff_comap_le.mp hx
  have hD (n : ℕ) : (fun ω => D n (ξ ω)) =ᵐ[P] P[Y n | g] := by
    refine ae_eq_condExp_of_forall_setIntegral_eq hg
      (Integrable.of_bound (hy n).aestronglyMeasurable b (ae_of_all _ (hb n)))
      (fun _ _ _ => (hi n).integrableOn) ?_ ?_
    · rintro _ ⟨A,hA,rfl⟩ _
      exact (he n A hA).symm
    exact ((hd n).comp (Measurable.of_comap_le (le_refl g))).aestronglyMeasurable
  have hL : (fun ω => liminf (fun n => D n (ξ ω)) atTop) =ᵐ[P] P[Z | g] := by
    filter_upwards [ae_all_iff.mpr hD,htlim] with ω hω hv
    exact (hv.congr (fun n => (hω n).symm)).liminf_eq
  constructor
  · have hup : P[Z | g] ≤ᵐ[P] P[fun _ => (1:ℝ) | g] :=
      condExp_mono hI (integrable_const _) (ae_of_all _ fun ω => (hZ ω).2)
    rw [condExp_const hg] at hup
    filter_upwards [hL,hup,condExp_nonneg (m:=g) (ae_of_all P fun ω => (hZ ω).1)]
      with ω hω h₁ h₀
    rw [hω]
    exact ⟨h₀,h₁⟩
  intro A hA
  exact (setIntegral_condExp hg hI (s:=ξ ⁻¹' A) ⟨A,hA,rfl⟩).symm.trans
    (integral_congr_ae (ae_restrict_of_ae hL.symm))

end Unified.Resolve.Decode
