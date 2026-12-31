import HeatDiss

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Local16 (driver cost_martingale cost_cover)

def siteRate (M : Model I) (i : I) (X : Ω → Unified.Theory11.Path I) (ω : Ω)
    (t : ℝ≥0) (y : ℝ) : ℝ :=
  if 0 < t ∧ y ∈ Ico (Unified.Theory11.cell M i) (Unified.Theory11.cell M i + M.l)
  then amp M i (X ω) t / M.l else 0

theorem siteRate_eq (M : Model I) (i : I) (X : Ω → Unified.Theory11.Path I) :
    driver (siteRate M i X) = whole M i X := by
  funext z
  unfold driver siteRate whole coarse Unified.Theory11.large
  by_cases hz : 0 < z.2.2.2
  · simp only [hz,max_eq_left hz.le,and_true]
    split <;> ring
  · simp [hz,max_eq_right (not_lt.mp hz)]

theorem sum_integrals {R : I → ℝ≥0 → Ω → ℝ}
    (h : ∀ i, Compensated N (whole M i X) (R i)) (D : Finset I) :
    Compensated N (driver (∑ i ∈ D, siteRate M i X)) (∑ i ∈ D, R i) := by
  classical
  induction D using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have hzero : driver (0 : Ω → ℝ≥0 → ℝ → ℝ) = 0 := by funext z; simp [driver]
    rw [hzero]
    exact Compensated.zero N
  | @insert i D hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    have had : ∀ f g : Ω → ℝ≥0 → ℝ → ℝ, driver (f + g) = driver f + driver g := by
      intro f g; funext z; simp [driver,add_mul]
    rw [had,siteRate_eq]
    exact (h i).add ih

theorem sum_drain {a : State I} (ha : 0 ≤ a)
    (hx : Forever M N (fun _ => 0) (fun _ => a) X) :
    ∃ (H : Ω → ℝ≥0 → ℝ → ℝ) (R : ℝ≥0 → Ω → ℝ), Compensated N (driver H) R ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, 0 ≤ (∑ i, X ω t i) ∧
        ∑ i, X ω t i ≤ (∑ i, a i) + (R t ω - R 0 ω) := by
  have hpos := forever_order (isStoppingTime_const F 0) hx hx
  choose R hR ad cad e using fun i => forever_increments hx i
  refine ⟨_,_,sum_integrals hR Finset.univ,?_⟩
  filter_upwards [hpos,ae_all_iff.mpr e] with ω hp he t
  have hn (s : ℝ≥0) : 0 ≤ X ω s := (hp le_rfl s bot_le).2 ha
  refine ⟨Finset.sum_nonneg fun i _ => hn t i,?_⟩
  have eq (i : I) := he i 0 t le_rfl (show 0 ≤ t from bot_le)
  have hd : (∑ i : I, ∫ u in Ioc (0:ℝ≥0) t, heat M (X ω u) i ∂Unified.Theory11.clock) ≤ 0 := by
    rw [← integral_finsetSum _ (fun i _ => heat_int M i ((hx t).paths ω) 0 t)]
    exact integral_nonpos (fun u => finite_heat_dissipation M (hn u))
  simp only [(hx t).start] at eq
  simp only [eq,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_apply]
  linarith

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.siteRate_eq
#print axioms Unified.Theory12.DC30.siteRate_eq
#check Unified.Theory12.DC30.sum_integrals
#print axioms Unified.Theory12.DC30.sum_integrals
#check Unified.Theory12.DC30.sum_drain
#print axioms Unified.Theory12.DC30.sum_drain
