import Unified.Poisson
import Mathlib.MeasureTheory.Measure.Regular

open MeasureTheory TopologicalSpace Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Stable.MarkedPRM

/-- On a finite window, integer masses on just a countable base force almost
every point to have mass at least one, by outer regularity. -/
theorem unit_atoms_of_basis (μ : Measure Point) [IsFiniteMeasure μ]
    (h : ∀ U : countableBasis Point, ∃ n : ℕ, μ U.val = n) :
    ∀ᵐ p ∂μ, 1 ≤ μ {p} := by
  have hb : ∀ᵐ p ∂μ, ∀ U : countableBasis Point, p ∈ U.val → 1 ≤ μ U.val := by
    apply ae_all_iff.mpr
    intro U
    obtain ⟨n,hn⟩ := h U
    by_cases hz : n = 0
    · have h₀ : μ U.val = 0 := by simp [hn,hz]
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h₀] with p hp hmem
      exact (hp hmem).elim
    · apply ae_of_all
      intro _ _
      rw [hn]
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr hz
  filter_upwards [hb] with p hp
  by_contra! hlt
  obtain ⟨U,hpU,hU,hU'⟩ := Set.exists_isOpen_lt_of_lt {p} 1 hlt
  obtain ⟨V,hV,hpV,hVU⟩ := (isBasis_countableBasis Point).exists_subset_of_mem_open
    (hpU (mem_singleton p)) hU
  exact hU'.not_ge ((hp ⟨V,hV⟩ hpV).trans (measure_mono hVU))

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} [IsProbabilityMeasure P] {a : Index} (D : MarkedPRM a P F)

/-- Intersect a deterministic finite-intensity window with a countable base
before applying the a.s. count representation. -/
theorem window_unit_atoms (W : Window a) :
    ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, p ∈ W.carrier → 1 ≤ D.N ω {p} := by
  let cut (U : countableBasis Point) : Window a :=
    ⟨U.val ∩ W.carrier, (isOpen_of_mem_countableBasis U.property).measurableSet.inter W.measurable,
      ((measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr W.finite)).ne⟩
  filter_upwards [D.version W,ae_all_iff.mpr (fun U => D.version (cut U))] with ω hw hcut
  have hf : IsFiniteMeasure ((D.N ω).restrict W.carrier) :=
    isFiniteMeasure_restrict.mpr (hw ▸ ENNReal.natCast_ne_top _)
  have h : ∀ U : countableBasis Point, ∃ n : ℕ, (D.N ω).restrict W.carrier U.val = n := by
    intro U
    rw [Measure.restrict_apply (isOpen_of_mem_countableBasis U.property).measurableSet]
    exact ⟨_,hcut U⟩
  apply (ae_restrict_iff' W.measurable).mp
  filter_upwards [unit_atoms_of_basis _ h] with p hp
  exact hp.trans (Measure.restrict_apply_le _ _)

/-- The deterministic exhaustion uses the σ-finite intensity, without any
assumption of local finiteness near marks of size zero. -/
theorem unit_atoms : ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, 1 ≤ D.N ω {p} := by
  let W (n : ℕ) : Window a :=
    ⟨spanningSets (intensity a) n, measurableSet_spanningSets _ _,
      (measure_spanningSets_lt_top _ _).ne⟩
  filter_upwards [ae_all_iff.mpr (fun n => D.window_unit_atoms (W n))] with ω hω
  filter_upwards [ae_all_iff.mpr hω] with p hp
  obtain ⟨n,hn⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  exact hp n hn

theorem atomic_support : ∀ᵐ ω ∂P, ∀ᵐ p ∂D.N ω, D.N ω {p} ≠ 0 := by
  filter_upwards [D.unit_atoms] with ω hω
  filter_upwards [hω] with p hp
  exact (zero_lt_one.trans_le hp).ne'

end Unified.Stable.MarkedPRM
