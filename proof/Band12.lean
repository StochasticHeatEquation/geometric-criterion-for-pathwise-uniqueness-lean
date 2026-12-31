import Path11
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

open ProbabilityTheory
namespace Physical
variable {Ω : Type} [MeasurableSpace Ω]

open scoped ENNReal
theorem density_zero (f : ℝ → ℝ) (hf : Measurable f) (hp : ∀ y, 0 ≤ f y)
    (h : ac f = 0) : ∀ᵐ y ∂(volume : Measure ℝ), f y = 0 := by
  have he := congrArg (fun m : Measure ℝ => m univ) h
  change ac f univ = (0 : Measure ℝ) univ at he
  rw [ac,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at he
  have hz := (lintegral_eq_zero_iff hf.ennreal_ofReal).mp he
  filter_upwards [hz] with y hy
  exact le_antisymm (ENNReal.ofReal_eq_zero.mp hy) (hp y)

variable (μ : Measure Ω) (T : ℝ) (ν : Ω → ℝ → Measure ℝ)
    (ρ : Ω → ℝ → ℝ → ℝ) (γ : ℝ)
def bandMean (Λ : Measure ℝ) (i : ℕ) :=
  ∫⁻ o, ∫⁻ t in Ioc 0 T, ∫⁻ y in Icc (-((i:ℝ)+1)) ((i:ℝ)+1),
    ∫⁻ z in Icc (1/((i:ℝ)+1)) ((i:ℝ)+1),
      exceptional ν (fun w s x => (ρ w s x)^γ) (o,t,y,z) ∂Λ ∂volume ∂volume ∂μ

theorem band_zero (hγ : 0 < γ) (Λ : Measure ℝ)
    (density : ∀ᵐ o ∂μ, ∀ᵐ t ∂clockVol T,
      ν o t = ac (ρ o t) ∧ Measurable (ρ o t) ∧ ∀ y, 0 ≤ ρ o t y)
    (i : ℕ) : bandMean μ T ν ρ γ Λ i = 0 := by
  unfold bandMean
  refine Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) (by simp)
  filter_upwards [density] with o ho
  refine Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) (by simp)
  filter_upwards [ho] with t ht
  obtain ⟨e,hm,hp⟩ := ht
  have he : ∀ᵐ y ∂(volume : Measure ℝ), ν o t = 0 → (ρ o t y)^γ = 0 := by
    by_cases h : ν o t = 0
    · filter_upwards [density_zero _ hm hp (e.symm.trans h)] with y hy
      exact fun _ => by rw [hy,Real.zero_rpow hγ.ne']
    exact Eventually.of_forall (fun _ z => (h z).elim)
  refine Eq.trans (lintegral_congr_ae (g := fun _ => 0) ?_) (by simp)
  filter_upwards [ae_restrict_of_ae he] with y hy
  have h0 (z : ℝ) : exceptional ν (fun w s x => (ρ w s x)^γ) (o,t,y,z) = 0 := by
    exact if_neg (fun h => h.2 (hy h.1))
  simp [h0]

theorem stable_power (hγ : 0 < γ) (Λ : Measure ℝ) (X : Ω → ℝ → Measure ℝ)
    (atom : Ω → ℝ → ℝ → ℝ → Prop) (count : ℕ → Ω → ℝ≥0∞)
    (density : ∀ᵐ o ∂μ, ∀ᵐ t ∂clockVol T,
      ν o t = ac (ρ o t) ∧ Measurable (ρ o t) ∧ ∀ y, 0 ≤ ρ o t y)
    (hm : ∀ i, Measurable (count i))
    (comp : ∀ i, (∫⁻ o, count i o ∂μ) = bandMean μ T ν ρ γ Λ i)
    (detect : ∀ᵐ o ∂μ, ∀ i,
      BadMark T (ν o) (fun t y => (ρ o t y)^γ) (atom o) i → 0 < count i o)
    (jump : ∀ᵐ o ∂μ, ∀ t ∈ Ioc 0 T, X o t univ ≠ ν o t univ →
      ∃ y z : ℝ, 0 < z ∧ atom o t y z ∧ (ρ o t y)^γ ≠ 0) :
    ∀ᵐ o ∂μ, LeftSafe T (X o) (ν o) :=
  stable_left μ X ν (fun o t y => (ρ o t y)^γ) atom count hm
    (fun i => (comp i).trans (band_zero μ T ν ρ γ hγ Λ density i)) detect jump
#print axioms density_zero
#print axioms band_zero
#print axioms stable_power
end Physical
end Gen.Par
