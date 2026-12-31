import Unified.RenewWalshBase

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {H : ℝ≥0 → Ω → ℝ → ℝ}

def shiftH (τ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) := H (τ ω+t) ω

omit m in
theorem pathEnergy_shift (τ : Ω → ℝ≥0) (H : ℝ≥0 → Ω → ℝ → ℝ) (t : ℝ≥0) (ω : Ω) :
    pathEnergy (shiftH τ H) t ω =
      ∫⁻ s in Ioc (τ ω:ℝ) (↑(τ ω+t) : ℝ), spatialEnergy H ω s := by
  let b := fun x : ℝ => (τ ω:ℝ) + x
  have hb : MeasurePreserving b volume volume := measurePreserving_add_left _ _
  have he : MeasurableEmbedding b := (Homeomorph.addLeft (τ ω:ℝ)).measurableEmbedding
  conv_rhs => rw [← hb.map_eq, he.restrict_map, he.lintegral_map]
  have ha : b ⁻¹' Ioc (τ ω:ℝ) (↑(τ ω+t) : ℝ) = Ioc (0:ℝ) t := by ext x; simp [b]
  rw [ha]
  refine setLIntegral_congr_fun measurableSet_Ioc fun x hx => ?_
  simp [spatialEnergy,shiftH,b,Real.toNNReal_add (τ ω).coe_nonneg hx.1.le]

omit [IsProbabilityMeasure P] in
theorem local_shift (τ : Ω → ℝ≥0) (hl : LocallySquareIntegrable P H) :
    LocallySquareIntegrable P (shiftH τ H) := by
  intro t
  filter_upwards [ae_all_iff.mpr fun n : ℕ => hl n] with ω hω
  obtain ⟨n,hn⟩ := exists_nat_gt (τ ω+t)
  rw [pathEnergy_shift]
  exact ne_top_of_le_ne_top (hω n)
    (lintegral_mono_set (Ioc_subset_Ioc (τ ω).coe_nonneg (NNReal.coe_le_coe.mpr hn.le)))

namespace Transport
abbrev μ (P : Measure Ω) := (volume : Measure ℝ).prod (P.prod (volume : Measure ℝ))
def back (τ : Ω → ℝ≥0) (p : ℝ × Ω × ℝ) := (p.1 - τ p.2.1,p.2)
def forward (τ : Ω → ℝ≥0) (p : ℝ × Ω × ℝ) := (p.1 + τ p.2.1,p.2)

include hτ in
theorem back_pres (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (back τ) (μ P) (μ P) := by
  have hm : Measurable τ := (initial_measurable hτ).mono ((filtration hτ).le _) le_rfl
  have he := (MeasurePreserving.id (P.prod (volume : Measure ℝ))).skew_product
    (g := fun z x => x - (τ z.1 : ℝ)) (μc := volume) (μd := volume)
    (measurable_snd.sub ((NNReal.continuous_coe.measurable.comp hm).comp measurable_fst.fst))
    (ae_of_all _ fun z => (measurePreserving_sub_right _ _).map_eq)
  exact Measure.measurePreserving_swap.comp (he.comp Measure.measurePreserving_swap)

include hτ in
theorem forward_pres (P : Measure Ω) [IsProbabilityMeasure P] :
    MeasurePreserving (forward τ) (μ P) (μ P) := by
  have hm : Measurable τ := (initial_measurable hτ).mono ((filtration hτ).le _) le_rfl
  have he := (MeasurePreserving.id (P.prod (volume : Measure ℝ))).skew_product
    (g := fun z x => x + (τ z.1 : ℝ)) (μc := volume) (μd := volume)
    (measurable_snd.add ((NNReal.continuous_coe.measurable.comp hm).comp measurable_fst.fst))
    (ae_of_all _ fun z => (measurePreserving_add_right _ _).map_eq)
  exact Measure.measurePreserving_swap.comp (he.comp Measure.measurePreserving_swap)

def pull (P : Measure Ω) [IsProbabilityMeasure P] : FieldL2 P →ₗᵢ[ℝ] FieldL2 P :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (back_pres hτ P)

end Transport
end Unified.Shift
