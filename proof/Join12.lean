import Acc12
import Unified.Theory09.Coefficient
open MeasureTheory Set Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j : ℝ} {T : ℝ≥0} {D : PathData Ω}
set_option maxHeartbeats 1200000

structure Realized (D : PathData Ω) (X : Unified.Paths.Process Ω) (u : Unified.Paths.Field Ω)
    (a j : ℝ) (T : ℝ≥0) (o : Ω) : Prop where
  horizon : D.T = T
  z : ∀ (s : ℝ≥0), s ≤ T → D.Z o s = ∫ y, witnessHeat a y ∂(X s o : Measure ℝ)
  mass : ∀ (s : ℝ≥0), s ≤ T → D.mass o s = (X s o).mass
  aj : ∀ (s : ℝ≥0), s ≤ T → D.Aj o s = (acc u j o s).toReal
  sq : ∀ (s : ℝ≥0), s ≤ T → D.A₂ o s = (acc u 2 o s).toReal
  ij : Integrable (en u j o) (Unified.Clock.spaceTime T)
  isq : Integrable (en u 2 o) (Unified.Clock.spaceTime T)

theorem smaller {o : Ω} (hi : Integrable (en u j o) (Unified.Clock.spaceTime T))
    (s : ℝ≥0) (hs : s ≤ T) : Integrable (en u j o) (Unified.Clock.spaceTime s) := by
  apply hi.mono_measure
  unfold Unified.Clock.spaceTime
  exact Measure.prod_mono (Measure.restrict_mono_set volume
    (show Ioc 0 (s:ℝ) ⊆ Ioc 0 (T:ℝ) from fun t ht => ⟨ht.1,ht.2.trans hs⟩)) le_rfl

theorem realize {o : Ω} (h : Realized D X u a j T o) (ha : 0 < a) (hj : 0 ≤ j) :
    Origin D X u a j T o ∧ EnergyLaw D (field u) j o := by
  have g : Origin D X u a j T o := by
    refine ⟨h.horizon,fun s hs => (h.z s hs).trans (anchor_eq ha _),h.mass,?_,?_⟩
    · intro s hs
      rw [h.aj s hs,← acc_exact hj o s (smaller h.ij s hs),ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
    · intro s hs
      rw [h.sq s hs,← acc_exact (by norm_num) o s (smaller h.isq s hs),
        ENNReal.ofReal_toReal ENNReal.ofReal_ne_top]
  refine ⟨g,original_energy o g hj (smaller h.ij) (smaller h.isq) ?_ ?_⟩
  · intro t ht
    exact ENNReal.toReal_nonneg.trans_eq (h.aj ⟨t,ht.1⟩ (ht.2.trans_eq h.horizon)).symm
  · intro t ht
    exact ENNReal.toReal_nonneg.trans_eq (h.sq ⟨t,ht.1⟩ (ht.2.trans_eq h.horizon)).symm

theorem join {μ : Measure Ω} [IsProbabilityMeasure μ] {α : ℝ} {ν : FiniteMeasure ℝ}
    [F.IsRightContinuous] [F.IsComplete μ]
    (path : Unified.Paths.PathData μ F α ν X u)
    (h : ∀ᵐ o ∂μ, Realized D X u a j T o) (ha : 0 < a) (hj : 0 ≤ j)
    (mr : Measurable (Function.uncurry (field u))) (i : ℕ) (t : ℝ≥0) :
    IsStoppingTime F (fun o => (capped D i t o : WithTop ℝ≥0)) ∧
    Integrable (Function.uncurry (gate (stop D i) (powerRate (field u) j))) (ST μ D.T) ∧
    Integrable (Function.uncurry (gate (stop D i) (squareRate (field u)))) (ST μ D.T) :=
  ⟨actual_stop path (h.mono fun _ ho => (realize ho ha hj).1) ha hj i t,
    stopped_rates μ D _ j i mr (h.mono fun _ ho => (realize ho ha hj).2)⟩
