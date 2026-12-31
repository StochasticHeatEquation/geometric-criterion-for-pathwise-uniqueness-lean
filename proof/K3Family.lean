import K3Corrected

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped ENNReal
open Unified.Theory12 Unified.Local19 Unified.Local19.AbsorptionSign
namespace SHEUnified.K3.Version

/-- The probability law and the sample space may depend on both indices.
No lower bound on an event probability enters the modulus. -/
theorem local_absorption_stability_corrected
    {α γ M : ℝ} (hα : α ∈ Ioc (1:ℝ) 2) (hγ : γ ∈ Ico (1/α) 1)
    {f : AbsorptionSign.Test} (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    {A : Set (ℝ → ℝ)}
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ HAP.mass128 a ≤ M)
    (hc : HAP.localCompact A)
    {ι : Type*} {l : Filter ι} {scale : ι → ℝ}
    (hd : ∀ i, scale i ∈ Ioc (0:ℝ) (1/2)) (lim : Tendsto scale l (𝓝 0))
    {J : ι → Type*} {Ω : (i : ι) → J i → Type*}
    [m : ∀ i j, MeasurableSpace (Ω i j)] (P : ∀ i j, Measure (Ω i j))
    [prob : ∀ i j, IsProbabilityMeasure (P i j)]
    (g : ∀ i j, Ω i j → ℝ → ℝ) (U η : ∀ i j, Ω i j → Source)
    (ag : ∀ i j, ∀ᵐ ω ∂P i j, g i j ω ∈ A)
    (mg : ∀ i j, Measurable (Function.uncurry (g i j)))
    (mu : ∀ i j, Measurable (Function.uncurry (U i j)))
    (raw : ∀ i j, ∀ᵐ ω ∂P i j,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ U i j ω (t,x)) ∧
      Integrable (sink γ f (U i j ω)) slab)
    (bulk : ∀ i j, ∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ ω ∂P i j, ∀ᵐ x ∂volume,
      U i j ω (t,x) = mild (scale i) γ f (g i j ω) (U i j ω) (t,x) + η i j ω (t,x))
    (final : ∀ i j, ∀ᵐ ω ∂P i j, ∀ᵐ x ∂volume,
      U i j ω (1,x) = mild (scale i) γ f (g i j ω) (U i j ω) (1,x) + η i j ω (1,x))
    (noise : ∀ a b : ℝ, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ j, ∀ t ∈ T,
      sizeAt (P i j) (Icc a b) (η i j) t ≤ ENNReal.ofReal ε) :
    ∀ a b : ℝ, ∀ ε > (0:ℝ), ∀ᶠ i in l, ∀ j,
      (∀ᵐ ω ∂P i j, IntegrableOn (fun x => U i j ω (1,x) -
        Unified.Theory06.Vague.transform γ f (g i j ω) x) (Icc a b)) ∧
      Integrable (fun ω => ∫ x in Icc a b,
        |U i j ω (1,x) - Unified.Theory06.Vague.transform γ f (g i j ω) x|) (P i j) ∧
      (∫ ω, (∫ x in Icc a b,
        |U i j ω (1,x) - Unified.Theory06.Vague.transform γ f (g i j ω) x|) ∂P i j) < ε := by
  intro a b ε he
  have hg : γ ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_of_lt_of_le (one_div_pos.mpr (zero_lt_one.trans hα.1)) hγ.1,hγ.2⟩
  obtain ⟨c,d,s,sp,ρ,rp,H⟩ := corrected_threshold hg hf sf ha hc a b he
  filter_upwards [lim.eventually (gt_mem_nhds sp),noise a b ρ rp,noise c d ρ rp]
    with i hi h₁ h₂
  intro j
  exact H (Ω i j) (P i j) (scale i) ⟨(hd i).1,le_of_lt hi⟩ (g i j) (U i j)
    (η i j) (ag i j) (mg i j) (mu i j) (raw i j) (bulk i j) (final i j)
    (h₁ j 1 ⟨zero_lt_one,le_rfl⟩) (h₂ j)

#check @local_absorption_stability_corrected
#print axioms local_absorption_stability_corrected
end SHEUnified.K3.Version
