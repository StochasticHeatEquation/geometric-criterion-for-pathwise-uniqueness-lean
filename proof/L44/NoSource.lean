import L44.One
import L43.Applied

/-! Empty insertion data supply both no-source budgets. In particular
the random start of a new segment need only be finite on each path. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {L δ M : ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} (hc : Multiplier F U c L)
    {I : ℝ × ℝ} {ξ ν : Ω → FiniteMeasure ℝ} {q r : Ω × ℝ≥0 × ℝ → ℝ}
    {K H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}


open Unified.Theory11.BandClosure

def noneInserted (F : Filtration ℝ≥0 m) : Inserts F 0 :=
  ⟨Fin.elim0,fun i => Fin.elim0 i,Fin.elim0,fun i => Fin.elim0 i⟩

variable [F.IsComplete P] [F.IsRightContinuous]
include hu hb hc in
theorem empty_limits (I : ℝ × ℝ) (T : ℝ≥0)
    (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν) :
    Limits D I T U c ξ ν 0 0 := by
  let V := openInterval I
  let R := noneInserted F
  have b : Nonempty (Budgets F P T (V.initial Wiener ξ + V.source Wiener 0)) := by
    have e : V.initial Wiener ξ + V.source Wiener (0 : Emission Ω) =
        data R (V.density Wiener) ξ := by
      funext ω p
      simp [data,beforeInput,Theory10.Window.source,Finset.univ_eq_empty]
      rfl
    rw [e]
    exact ⟨insertBudgets (killed V) R _ (V.density_meas Wiener) (killed_atom V) hx T⟩
  have b' : Nonempty (Budgets F P T (startFlow ν + sourceFlow 0)) := by
    have e : startFlow ν + sourceFlow (0 : Emission Ω) = data R freeK ν := by
      funext ω p
      simp [data,beforeInput,sourceFlow,Finset.univ_eq_empty]
      rfl
    rw [e]
    exact ⟨insertBudgets freeHeat R freeK free_meas free_atom hy T⟩
  obtain ⟨B⟩ := b
  obtain ⟨C⟩ := b'
  obtain ⟨s,K,h,_⟩ := chain_budget D hu hb hc (stable_heat_restricts (some I)) B
  obtain ⟨_,H,_,f⟩ := chain_budget D hu hb hc free_heat_restricts C
  exact ⟨s,⟨K,h⟩,H,f.bands⟩

end Unified.DotTakeover.L44
