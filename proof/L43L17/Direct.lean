import L43L17.Version
import L43L17.MarkEntry
import L43L17.WalshEntry
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


variable {l t : ℝ≥0} {f : ℝ≥0 × ℝ → ℝ}
    {G : ℝ≥0 → Ω → ℝ → ℝ} [F.IsRightContinuous]

open SHEUnified.PairFive.Repair
open Unified.Theory07.Killing (s_pos)
variable {A₀ : ℝ} (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t)
  E B u b (initial p) X Y)
  (V : Versions P F (roll p X)) (z : Stopped P F (roll p X) H a A₀)

include g

theorem on_marked (D : MarkedPRM α P F)
    (hm : Signed43.MassLaw P (after F p.t) (stable45 (Shift.prm D p.t))
      (sealed p) steps (2-p.t) d u (initial p) X)
    (D₀ : ℝ) (hq : 2 < q) (me : MeasurableSet ((version_trial V z).success c C)) :
    FarPair.OnStable ((version_trial V z).label D₀ hq p.hk (s_pos j) me) D :=
  marked_driver g ((version_trial V z).label D₀ hq p.hk (s_pos j) me) rfl rfl V.test_eq V.test_right D hm

theorem on_white (W : WhiteNoise P F)
    (hm : Signed43.MassLaw P (after F p.t) (WhiteRead45 (Shift.white W p.t))
      (sealed p) steps (2-p.t) d u (initial p) X)
    (D₀ : ℝ) (hq : 2 < q) (me : MeasurableSet ((version_trial V z).success c C)) :
    FarPair.OnWalsh ((version_trial V z).label D₀ hq p.hk (s_pos j) me) W :=
  walsh_driver g ((version_trial V z).label D₀ hq p.hk (s_pos j) me) rfl rfl V.test_eq V.test_right W hm

omit g [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem physical_row :
    let t := version_trial V z
    let ν := (roll p X).ν
    t.t = p.t ∧ t.x = p.x ∧ t.J = p.ball ∧ t.w = z.w ∧ t.cut = z.cut ∧ t.M = z.M ∧
    (∀ w, (ν p.t w).toMeasure = (p.δ w).toMeasure.restrict (p.ball p.t)) ∧
    (∀ r ∈ Icc t.t 2, ∀ᵐ w ∂P, (ν r w).toMeasure (t.J r)ᶜ = 0) ∧
    (∀ r ∈ Icc t.t 2, ∀ᵐ w ∂P, t.mass r w = (ν r w).toMeasure.real univ) ∧
    (∀ v ∈ Icc t.t 2, ∀ r ∈ Icc t.t v, ∀ᵐ w ∂P, t.X v r w =
      ∫ y, FarPair.survival Wiener coord t.J r v y ∂(ν r w).toMeasure) ∧
    (∀ᵐ w ∂P, IsRightContinuousOn (fun r => t.mass r w) (Icc t.t 2)) ∧
    t.KilledAt PathR :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,(roll p X).entry,
    fun _ hr => ae_of_all _ ((roll p X).support hr),V.mass_eq,V.test_eq,
    V.mass_right,version_killed V z⟩

end DS5.RealRows.Same43
