import DS5InputDensity

/-! Convert an actual unnormalised image bound on the cut into the
    bounded-test density required by Rectangle. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Grid
set_option maxHeartbeats 1400000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u w
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {q H a K A h k b R c C U V : ℝ}
  {p n : Trial P F q H a K A h} {X : Paths.Process Ω} {θ η : Ω → Ω} {δ : Ω → State}
  {E : Type} [MeasurableSpace E] {N : Ω → E} {μ : State} {r : ℝ≥0}
  {S T : Set Ω} {L : ℝ≥0}
open SHEUnified.PairFive (labels finite_labels)
open Dot03Separation (Wp Wm)
open DS5.Detection
variable {β D α γ c₂ p₀ ξ M m₀ : ℝ} {hq : 2 < q} {hk : 0 < K}
  {z : Stage.{u,w} q H a β K A D hq hk}
  {Y : Paths.Process z.Ω} {T₀ : labels z.h → z.Ω → z.Ω}
open Unified.Couple Unified.Stable Unified.Local16 Unified.Theory07.Killing
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open G23.JointLaw (WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (futureArray)
open DS5.Cut (InitialMean DeterministicGrowth white_use marked_use)
variable {r₀ : ℝ} {j : Stable.Index} {W : GaussianAt z} {D₀ : PoissonAt j z}


theorem tests_of_image (mθ : Measurable θ)
    (bd : (P.restrict S).map θ ≤ (L:ℝ≥0∞) • P) :
    TestDensity P S θ L := by
  obtain ⟨g,mg,hg,_,law⟩ :=
    density_of_bound bd MeasurableSet.univ (ae_of_all _ (fun _ => mem_univ _))
  refine ⟨g,mg,hg,?_⟩
  intro f mf _
  rw [← integral_map mθ.aemeasurable mf.aestronglyMeasurable,law,
    integral_withDensity_eq_integral_toReal_smul mg.ennreal_ofReal
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (hg.mono fun x hx => ?_)
  simp only [smul_eq_mul,ENNReal.toReal_ofReal hx.1]

theorem rectangle_of_image
    (data : letI := z.m; letI := z.pr; ∀ e, let p := z.d true e;
      Measurable (T₀ e) ∧ (z.P.restrict p.cut).map (T₀ e) ≤ (L:ℝ≥0∞) • z.P ∧
      (z.d false e).w =ᵐ[z.P] p.w ∧ (∀ᵐ x ∂z.P.restrict p.cut, p.w (T₀ e x) = p.w x))
    (lower : letI := z.m; letI := z.pr; letI : Fintype (labels z.h) := (finite_labels z.hh).fintype;
      m₀ ≤ ∫ x, ∑ e, (z.d true e).w x ∂z.P) :
    Rectangle z T₀ L m₀ := by
  letI := z.m
  letI := z.pr
  refine ⟨fun e => ?_,lower⟩
  obtain ⟨hm,hb,eq,inv⟩ := data e
  exact ⟨tests_of_image hm hb,eq,inv⟩

#print axioms tests_of_image
#print axioms rectangle_of_image
end DS5.Grid
