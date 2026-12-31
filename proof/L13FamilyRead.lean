import L13Family
import OrderTerminal

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace Topology Unified.Conv
namespace OrderChain.StabilityB
open Unified Unified.Conv Unified.Couple.Lip Unified.Theory10 Unified.Group16Stop
open Unified.LinearInputs16
open Unified.LinearInputs16.Unique (cut cut_le cut_eq cut_cover cut_stop cut_bound)
open OrderChain.Gaussian (inputEnergy vectorErr same_W_vector_limit)
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
  {T : ℝ≥0} {u v b : ScalarField Ω} {D : Set ℝ} {A : Heat}
  {L η : ℝ} {σ τ : Ω → ℝ≥0} {μ : Start Ω} {R : Source Ω}

open OrderChain.Projection
variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
variable {d d' : Ω → Plane → ℝ} {z : ScalarField Ω}

open SHEUnified.R2
open OrderChain.Spread (base smooth spread_bound spread_exact smooth_mem base_mem raw spread)
variable {δ : Option (ℝ × ℝ)} {hδ : ValidDomain δ} {n : ℕ} {I : Inserts F n} {U : ℕ → ScalarField Ω}


variable {B : Integral P F T}

open Unified.LinearInputs16.Unique
open OrderChain.Terminal
variable {K : Rows A} {f : ℝ → ℝ} {M : ℝ} {t : ℝ≥0}

lemma fixed_driver_limit (ha : ScalarAdapted B) (hu : ∀ k, FieldL2 P F T (U k))
    (hv : FieldL2 P F T v) (he : Tendsto (fun k => sq P T (U k - v)) atTop (𝓝 0)) :
    TendstoInMeasure P (fun k => B.scalar (U k) T) atTop (B.scalar v T) := by
  let X := fun k => B.scalar (U k - v) T
  have hm (k) : Measurable (X k) := (ha _ ((hu k).sub hv) T le_rfl).mono (F.le T) le_rfl
  have h₂ := ENNReal.Tendsto.const_mul (a:=((B.a:ℝ≥0∞)+1)) he (Or.inr (by simp))
  rw [mul_zero] at h₂
  have hx : Tendsto (fun k => eLpNorm (X k) 2 P) atTop (𝓝 0) := by
    apply from_second hm
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₂
      (fun _ => zero_le) ?_
    intro k
    by_cases hh : sq P T (U k-v) = ∞
    · simp [hh]
    exact (B.scalar_variance _ ((hu k).sub hv) hh).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le) zero_le)
  apply tendstoInMeasure_of_tendsto_eLpNorm (p:=2) two_ne_zero
  refine hx.congr' (Eventually.of_forall fun k => ?_)
  exact eLpNorm_congr_ae (scalar_sub B (hu k) hv)

theorem Family.stopped_reading (a : Family B D A b d hδ I v U)
    (ha : ScalarAdapted B) (hd : KernelDom K) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M) (t : ℝ≥0) (j : ℕ) :
    let G := part (layer T (base hδ I) j) t D K f b
    TendstoInMeasure P (fun k => B.scalar (G (U k)) T) atTop (B.scalar (G v) T) := by
  intro G
  obtain ⟨η,hη,hr⟩ := half_level B.a L
  have hs := layer_stop (base_mem hδ T I P) j
  have hl := a.energy_limit ha hD hb hη hr j
  apply fixed_driver_limit ha (fun k => part_mem hd hD hf hm hb (a.approximants k).1 hs t)
    (part_mem hd hD hf hm hb a.actual.1 hs t)
  have hlim := ENNReal.Tendsto.const_mul (a:=bound M L η T) hl (Or.inr bound_fin)
  rw [mul_zero] at hlim
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun _ => zero_le) (fun k => part_bound hd hD hm hb hη _ _ (U k) v)

theorem Family.reading (a : Family B D A b d hδ I v U)
    (ha : ScalarAdapted B) (hd : KernelDom K) (hD : MeasurableSet D)
    (hb : Multiplier F D b L) (hf : Measurable f) (hm : ∀ y, ‖f y‖ ≤ M)
    (ht : t ≤ T) (j : ℕ) {k : ℕ → ℕ} (hk : StrictMono k) :
    ∃ l : ℕ → ℕ, StrictMono l ∧ ∀ᵐ ω ∂P, layer T (base hδ I) j ω = T →
      Tendsto (fun i => B.scalar (testField D K f t b (U (k (l i)))) t ω) atTop
        (𝓝 (B.scalar (testField D K f t b v) t ω)) := by
  have hlim := a.stopped_reading ha hd hD hb hf hm t j
  obtain ⟨l,hl,hp⟩ := (hlim.comp hk.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨l,hl,?_⟩
  have hs := layer_stop (base_mem hδ T I P) j
  have h₁ i := part_at B hd hD hf hm hb (a.approximants i).1 hs ht
  have h₂ := part_at B hd hD hf hm hb a.actual.1 hs ht
  filter_upwards [hp,ae_all_iff.mpr h₁,h₂] with ω hw he he' hω
  rw [← he' hω]
  exact hw.congr' (Eventually.of_forall fun i => he _ hω)

end OrderChain.StabilityB
#print axioms OrderChain.StabilityB.Family.reading
