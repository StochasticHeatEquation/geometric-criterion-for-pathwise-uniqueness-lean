import Unified.Local16.Atom
import Unified.TailStable

/-! The r2287 stable-integral-atom-jumps candidate with the project's
finite-horizon amplitude clock and its canonical compensated integral. -/
open MeasureTheory Set Filter Topology Unified.Stable
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local16

variable {a : Index} {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
  {P : Measure Ω} [IsProbabilityMeasure P] {D : MarkedPRM a P F}
  {H : Ω → ℝ≥0 → ℝ → ℝ} {T : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

def sliceJumps (D : MarkedPRM a P F) (H : Ω → ℝ≥0 → ℝ → ℝ)
    (T : ℝ≥0) (I : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, let J := fun t => I t ω;
    (∀ p : Point, D.N ω {p} ≠ 0 → 0 < p.1 → p.1 ≤ T →
      J p.1 - Function.leftLim J p.1 = p.2.2 * H ω p.1 p.2.1) ∧
    (∀ t : ℝ≥0, 0 < t → t ≤ T → (∀ p : Point, p.1 = t → D.N ω {p} = 0) →
      J t - Function.leftLim J t = 0) ∧
    (∀ t : ℝ≥0, 0 < t → t ≤ T → Function.leftLim J t ≤ J t)

theorem slice_jumps (hm : Measurable[F.predictable.prod (borel ℝ)]
    (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2)) (hn : ∀ ω s y, 0 ≤ H ω s y)
    (hi : IsIntegral D (fun ω p => markedSlice H 0 T univ (ω,p)) I) :
    sliceJumps D H T I := by
  have hp := markedSlice_pred (H := H) hm MeasurableSet.univ 0 T
  filter_upwards [integral_fibre_limit hp hi T, time_simple D, D.all_atoms_ge_one,
    D.all_atoms_positive, time_cases D] with ω hw hs ha hb hc
  intro J
  have he (t) (ht : 0 < t) (hle : t ≤ T) :
      J t - Function.leftLim J t =
        ∫ p in fibre t, markedSlice H 0 T univ (ω,p) ∂D.N ω := by
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, ht⟩
    have hl := (tendsto_const_nhds (x := I t ω)).sub (hw t ht hle)
    simp only [sub_sub_cancel] at hl
    rw [leftLim_eq_of_tendsto (f := J) hl, sub_sub_cancel]
  have hj (p : Point) (hN : D.N ω {p} ≠ 0) (ht : 0 < p.1) (hle : p.1 ≤ T) :
      J p.1 - Function.leftLim J p.1 = p.2.2 * H ω p.1 p.2.1 := by
    rw [he _ ht hle, time_dirac (ha p hN) (hs _ ht), integral_dirac, markedSlice,
      indicator_of_mem (show p ∈ (univ : Set Point) ∩ Prod.fst ⁻¹' Ioc (0:ℝ≥0) T
        from ⟨mem_univ _,ht,hle⟩), max_eq_left (hb p hN).le, mul_comm]
  have hz (t : ℝ≥0) (ht : 0 < t) (hle : t ≤ T)
      (hem : ∀ p : Point, p.1 = t → D.N ω {p} = 0) : J t - Function.leftLim J t = 0 := by
    rcases hc t ht with h | ⟨p,hpt,hN,_⟩
    · rw [he t ht hle,h,integral_zero_measure]
    · exact (hN (hem p hpt)).elim
  refine ⟨hj,hz,fun t ht hle => sub_nonneg.mp ?_⟩
  by_cases hem : ∀ p : Point, p.1 = t → D.N ω {p} = 0
  · exact (hz t ht hle hem).ge
  push Not at hem
  obtain ⟨p,rfl,hN⟩ := hem
  rw [hj p hN ht hle]
  exact mul_nonneg (hb p hN).le (hn _ _ _)

theorem stable_integral_atom_jumps [F.IsComplete P] (D : MarkedPRM a P F)
    (hm : Measurable[F.predictable.prod (borel ℝ)]
      (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.2 p.1.1 p.2))
    (hn : ∀ ω s y, 0 ≤ H ω s y) (hc : ∀ᵐ ω ∂P, amplitudeClock a H 0 T ω < ∞) :
    ∃ I : ℝ≥0 → Ω → ℝ, IsIntegral D (fun ω p => markedSlice H 0 T univ (ω,p)) I ∧
      Adapted F I ∧ (∀ ω, IsCadlag (fun t => I t ω)) ∧ sliceJumps D H T I := by
  have hl := localCost_slice (H := H) hm univ hc
  have hp := markedSlice_pred (H := H) hm MeasurableSet.univ 0 T
  exact ⟨_,D.integral_spec hl hp,D.integral_adapted hl hp,D.integral_cadlag hl hp,
    slice_jumps hm hn (D.integral_spec hl hp)⟩

end Unified.Local16
