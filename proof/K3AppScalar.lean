import K3Family
import K3Scalar

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped ENNReal
open Unified.Theory12 Unified.Local19 Unified.Local19.AbsorptionSign

namespace SHEUnified.K3

variable {γ δ t ε M : ℝ} {f : AbsorptionSign.Test} {I J : Set ℝ}
  {A : Set (ℝ → ℝ)} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {g : Ω → ℝ → ℝ} {η : Ω → Source}


namespace Version

variable {U : Ω → Source}

theorem apply_corrected
    (hγ : γ ∈ Ioo (0:ℝ) 1) (hf : ∀ x, 0 ≤ f x) (sf : HasCompactSupport (⇑f))
    (ha : ∀ a ∈ A, Integrable a ∧ 0 ≤ᵐ[volume] a ∧ HAP.mass128 a ≤ M)
    (hc : HAP.localCompact A) (a b : ℝ) (he : 0 < ε) :
    ∃ c d : ℝ, ∃ s > (0:ℝ), ∃ ρ > (0:ℝ),
    ∀ (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (δ : ℝ) (_ : δ ∈ Ioc 0 s) (g : Ω → ℝ → ℝ) (U η : Ω → Source),
    (∀ᵐ ω ∂P, g ω ∈ A) → Measurable (Function.uncurry g) →
    Measurable (Function.uncurry U) →
    (∀ᵐ ω ∂P,
      (∀ᵐ t ∂volume.restrict (Ioo (0:ℝ) 1), ∀ᵐ x ∂volume, 0 ≤ U ω (t,x)) ∧
      Integrable (sink γ f (U ω)) slab) →
    (∀ t ∈ T, Measurable (fun p : Ω × ℝ => η p.1 (t,p.2))) →
    (∀ t ∈ T, ∀ᵐ x ∂volume, ∀ᵐ ω ∂P,
      U ω (t,x) = mild δ γ f (g ω) (U ω) (t,x) + η ω (t,x)) →
    sizeAt P (Icc a b) η 1 ≤ ENNReal.ofReal ρ →
    (∀ t ∈ T, sizeAt P (Icc c d) η t ≤ ENNReal.ofReal ρ) →
    (∀ᵐ ω ∂P, IntegrableOn (fun x => U ω (1,x) -
      Unified.Theory06.Vague.transform γ f (g ω) x) (Icc a b)) ∧
    Integrable (fun ω => ∫ x in Icc a b,
      |U ω (1,x) - Unified.Theory06.Vague.transform γ f (g ω) x|) P ∧
    (∫ ω, (∫ x in Icc a b,
      |U ω (1,x) - Unified.Theory06.Vague.transform γ f (g ω) x|) ∂P) < ε := by
  obtain ⟨c,d,s,sp,ρ,rp,H⟩ := corrected_threshold hγ hf sf ha hc a b he
  refine ⟨c,d,s,sp,ρ,rp,?_⟩
  intro Ω _ P _ δ hδ g U η ag mg mu raw me eqn one times
  let R := residual δ γ f g U
  have point (ω : Ω) (p : Plane) : U ω p = mild δ γ f (g ω) (U ω) p + R ω p :=
    sub_eq_iff_eq_add'.mp (show U ω p - mild δ γ f (g ω) (U ω) p = R ω p from rfl)
  have size (t : ℝ) (ht : t ∈ T) (I : Set ℝ) : sizeAt P I R t = sizeAt P I η t :=
    scalar_section_size mg mu (me t ht) (eqn t ht)
  refine H Ω P δ hδ g U R ag mg mu raw ?_ ?_ ?_ ?_
  · exact ae_of_all _ fun t => ae_of_all _ fun ω => ae_of_all _ fun x => point ω (t,x)
  · exact ae_of_all _ fun ω => ae_of_all _ fun x => point ω (1,x)
  · rwa [size 1 ⟨zero_lt_one,le_rfl⟩]
  · intro t ht
    rw [size t ht]
    exact times t ht

#check apply_corrected
#print axioms apply_corrected
end Version
end SHEUnified.K3
