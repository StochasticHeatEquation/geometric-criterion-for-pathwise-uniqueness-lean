import Unified.DotTakeover.Survival.G19DifferenceExact
import Unified.DotTakeover.Survival.G19GivenPower

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local17.Physical Unified.Theory03.Forward
open scoped NNReal ENNReal Topology Pointwise

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ

open Unified.Theory03

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {Z : Paths.Process Ω} {δ : FM} {α γ : ℝ}

theorem OriginalGap.adapted (h : OriginalGap P F δ Z α γ) : Adapted F Z := by
  obtain ⟨ν,X,U,x,u,z,split,_,_,noises⟩ := h
  rcases noises with ⟨_,A,W,V,top,low,_⟩|⟨a,_,A,D,V,top,low,_⟩
  · exact original_difference_adapted top.paths.adapted low.paths.adapted split
  exact original_difference_adapted top.paths.adapted low.paths.adapted split

theorem original_occupied (h : GivenPower P F δ Z α γ ∨ OriginalGap P F δ Z α γ)
    (t : ℝ≥0) {A : Set ℝ} (ha : MeasurableSet A) :
    MeasurableSet[F t] {w | 0 < (Z t w).toMeasure A} := by
  have ad : Adapted F Z := h.elim (fun power => power.readings.1.ad) OriginalGap.adapted
  exact ad t (measurable_occupied ha)

/-- The actual increment coefficient is the nonnegative real root in the
statement, including the two zero sets and the critical exponent. -/
theorem increment_formula (ha : 1 < α) (hg : 1/α ≤ γ) (u z : ℝ≥0) :
    (rootAmp α (α*γ) u z : ℝ) =
      (((u:ℝ) + z)^(α*γ) - (u:ℝ)^(α*γ))^(1/α) ∧
    (z:ℝ)^(α*γ) ≤ (rootAmp α (α*γ) u z : ℝ)^α := by
  have hp := zero_lt_one.trans ha
  have hj := (div_le_iff₀' hp).mp hg
  refine ⟨?_,amp_lower hp hj _ _⟩
  have e : (rootAmp α (α*γ) u z : ℝ)^α = ((u:ℝ)+z)^(α*γ) - (u:ℝ)^(α*γ) := by
    rw [amp_power hp hj,mix_power hj,NNReal.coe_add,max_eq_left]
    exact sub_nonneg.mpr (Real.rpow_le_rpow u.coe_nonneg (le_add_of_nonneg_right z.coe_nonneg)
      (zero_le_one.trans hj))
  rw [← e,one_div,Real.rpow_rpow_inv (NNReal.coe_nonneg _) hp.ne']

/-- One choice of all costs for every admissible basis and actual input.
The compact cost depends on t and L only after the parameters are fixed. -/
theorem difference_survival_original {α γ : ℝ}
    (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1) :
    let k := powerIndex α γ
    ∃ (D R : ℝ) (K : ℝ → ℝ → ℝ), 0 < D ∧ 4 ≤ R ∧ (∀ t L, 0 < K t L) ∧
      ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
        {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
        {δ : FM} {Z : Paths.Process Ω},
        (GivenPower P F δ Z α γ ∨ OriginalGap P F δ Z α γ) →
        (∀ t : ℝ, 0 < t → ∀ J : Set ℝ, J.OrdConnected →
          (∀ x ∈ J, ∀ y ∈ J, |x-y| ≤ Real.sqrt t) →
          MeasurableSet[F t.toNNReal] {w | 0 < (Z t.toNNReal w).toMeasure J} ∧
          P.real {w | 0 < (Z t.toNNReal w).toMeasure J} ≤
            D * t^(-(k+1/2)) *
              (∫ z, (∫ y in J + Ioo (-(4*R*Real.sqrt t)) (4*R*Real.sqrt t),
                heatKernel t (z-y)) ∂δ.toMeasure)) ∧
        (∀ t : ℝ, 0 < t → t ≤ 1 → ∀ L : ℝ,
          MeasurableSet[F t.toNNReal] {w | 0 < (Z t.toNNReal w).toMeasure (Icc (-L) L)} ∧
          P.real {w | 0 < (Z t.toNNReal w).toMeasure (Icc (-L) L)} ≤
            K t L * (∫ y, heatKernel 4 y ∂δ.toMeasure)) := by
  obtain ⟨D,R,hd,hr,est⟩ := difference_survival_literal.{v} ha hg
  let k := powerIndex α γ
  refine ⟨D,R,fun t L => max 1 (compactCost k D R t L),hd,hr,
    fun _ _ => zero_lt_one.trans_le (le_max_left ..),?_⟩
  intro Ω m P pr F ic rc δ Z h
  have a := est (P := P) (F := F) (δ := δ) (Z := Z) (h.imp givenPower_iff.mp id)
  constructor
  · intro t ht J ord wid
    exact ⟨original_occupied h _ ord.measurableSet,a.1 t ht J ord (width_iff.mpr wid)⟩
  intro t ht h1 L
  exact ⟨original_occupied h _ measurableSet_Icc,
    (a.2 t ht h1 L).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (Local18.moment_nonneg δ 4))⟩

end SHEUnified.Group19
end

#check @SHEUnified.Group19.OriginalGap.adapted
#print axioms SHEUnified.Group19.OriginalGap.adapted
#check @SHEUnified.Group19.original_occupied
#print axioms SHEUnified.Group19.original_occupied
#check @SHEUnified.Group19.increment_formula
#print axioms SHEUnified.Group19.increment_formula
#check @SHEUnified.Group19.difference_survival_original
#print axioms SHEUnified.Group19.difference_survival_original
