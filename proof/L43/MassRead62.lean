import L43.ZeroBase

/-! A single choice of mass version and calendar works at all prescribed
terminal times. The exceptional set for the entire earlier path may depend
on the terminal time. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Merge43
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2 Unified.Theory07.Killing Unified.DotTakeover Unified.DotTakeover.L44
open Unified.Conv Unified.Couple.Lip Unified.Group16Stop Unified.LinearInputs16
open Unified.Theory11.BandClosure
open scoped Unified.Conv
set_option maxHeartbeats 850000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ScalarField Ω} {T t : ℝ≥0} {L : ℝ}
    {ξ ν : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {I : ℝ × ℝ} {W : WhiteNoise P F} {R : Noise45 Ω}
    [F.IsComplete P] [F.IsRightContinuous]

def Backward (P : Measure Ω) (F : Filtration ℝ≥0 m) (R : Noise45 Ω)
    (G : Set (ℝ≥0 × ℝ)) (r : List Stage) (T : ℝ≥0) (c u v : ScalarField Ω)
    (ξ ν : Law Ω) (X Y : ℝ≥0 → Law Ω) : Prop :=
  ∃ A J, Checked45 P F R G r T c u ξ X A ∧ Domination45 P F R T c v ν X Y J ∧
    ∀ t ≤ T,
      (P[regular45 X T t | F 0] =ᵐ[P] fun ω =>
        ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ G} ∂(ξ ω).toMeasure) ∧
      ∃ K, At45 P F R G T c u ξ X A t K ∧
        ∀ᵐ ω ∂P, plus45 ξ (A.weight t) K t ω = regular45 X T t ω ∧
          ∀ s ≤ t, 0 ≤ plus45 ξ (A.weight t) K s ω ∧
            plus45 ξ (A.weight t) K s ω ≤ regular45 X T s ω ∧
            regular45 X T s ω ≤ freePath45 ν J s ω

omit [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem collect (h : ∃ A J, Checked45 P F R G r T c u ξ X A ∧
    Domination45 P F R T c v ν X Y J) : Backward P F R G r T c u v ξ ν X Y := by
  obtain ⟨A,J,g,h⟩ := h
  exact ⟨A,J,g,h,g.all_earlier h⟩

theorem stable_no_source (D : MarkedPRM a P F) (hu : MeasurableSet U)
    (hb : Bornology.IsBounded U) (hc : Multiplier F U c L)
    (hp : Plan G r T) (hx : Measurable[F 0] ξ) (hy : Measurable[F 0] ν)
    (h0 : under P ξ ν) (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0 : ℝ≥0),x) ∈ G)
    (hn : ∀ s ω y, 0 ≤ c s ω y)
    (base : ZeroOrder D (0,1) T U c)
    (small : ∀ z ∈ r, ZeroOrder (Shift.prm D z.cut) z.domain z.length U (L44.later z.cut c)) :
    ∃ u v X Y, StableEvolution D none T c v ν .empty Y ∧
      Run D G r T U c u v ξ X Y ∧
      (Integrable (fun ω => ((ξ ω).mass : ℝ)) P → Root45 P a.val T c v →
        Backward P F (stable45 D) G r T c u v ξ ν X Y) := by
  obtain ⟨v,Y,hv⟩ := positive D hu hb hc hy hn base
  obtain ⟨u,X,g,h⟩ := Restart43.expanded_regular D hu hb hc hp hx h0 hs hv small
  exact ⟨u,v,X,Y,hv,g,fun hi hr => collect (g.below45 (h hi hr) hv hr)⟩

end Unified.Theory11.Merge43
#print axioms Unified.Theory11.Merge43.stable_no_source
