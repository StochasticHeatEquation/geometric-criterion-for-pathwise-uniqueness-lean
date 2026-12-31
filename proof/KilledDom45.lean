import KilledFree45

/-! Simultaneous domination by a version of the original free mass.
Only its noise part needs to be a true martingale. The free initial
mass need not be integrable. -/
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.DotTakeover.L44
open Unified Unified.Stable Unified.Theory10 Unified.Theory10.Window
open SHEUnified.R2
open Unified.Theory07.Killing (Wiener Wiener_brownian)
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} {D : MarkedPRM a P F}
    {U : Set ℝ} {c u v : ℝ≥0 → Ω → ℝ → ℝ} {T s : ℝ≥0} {L : ℝ}
    {ξ : Law Ω} {X Y : ℝ≥0 → Law Ω} {G : Set (ℝ≥0 × ℝ)} {r : List Stage}
    {z : Stage} {A : Calendar45} {t : ℝ≥0} {W : WhiteNoise P F} {R : Noise45 Ω}

open RegularizedBounds (mass)
open Unified.Gaussian (pair)
open Unified.Resolve
open Unified.Theory10.Window

variable {ν : Law Ω} {I J : ℝ≥0 → Ω → ℝ}

structure Domination45 (P : Measure Ω) (F : Filtration ℝ≥0 m) (R : Noise45 Ω)
    (T : ℝ≥0) (c v : ℝ≥0 → Ω → ℝ → ℝ)
    (ν : Law Ω) (X Y : ℝ≥0 → Law Ω) (J : ℝ≥0 → Ω → ℝ) : Prop where
  physical : R (freeTest45 T c v) J
  mart : Martingale J F P
  maximum : Peak45 P J T
  version : ∀ s ≤ T, mass Y s =ᵐ[P] freePath45 ν J s
  simultaneous : ∀ᵐ ω ∂P, IsCadlag (fun s => freePath45 ν J s ω) ∧
    ∀ s ≤ T, regular45 X T s ω ≤ freePath45 ν J s ω

omit [IsProbabilityMeasure P] in
theorem Domination45.compare (g : Domination45 P F R T c v ν X Y J) (ht : t ≤ T)
    (h : At45 P F R G T c u ξ X A t I) :
    ∀ᵐ ω ∂P, plus45 ξ (A.weight t) I t ω = regular45 X T t ω ∧
      ∀ s ≤ t, 0 ≤ plus45 ξ (A.weight t) I s ω ∧
        plus45 ξ (A.weight t) I s ω ≤ regular45 X T s ω ∧
        regular45 X T s ω ≤ freePath45 ν J s ω := by
  filter_upwards [g.simultaneous,h.simultaneous] with ω hw hv
  exact ⟨hv.1,fun s hs => ⟨(hv.2 s hs).1,(hv.2 s hs).2,hw.2 s (hs.trans ht)⟩⟩

omit [IsProbabilityMeasure P] in
theorem ordered_right45 (ho : Ordered45 P T u v) : Ordered45 P T v v :=
  ho.mono fun _ hw => hw.mono fun _ hp => ⟨hp.1.trans hp.2,le_rfl⟩

variable [F.IsComplete P] [F.IsRightContinuous]

theorem stable_dom45 (hy : StableEvolution D none T c v ν .empty Y)
    (h : Regular45 P F A (stable45 D) T c u ξ X)
    (ho : ∀ s ≤ T, under P (X s) (Y s))
    (hv : Ordered45 P T u v) (hr : Root45 P a.val T c v) :
    ∃ J, Domination45 P F (stable45 D) T c v ν X Y J := by
  have g := free_stable45 hy
  obtain ⟨J,hj,_⟩ := g T le_rfl
  have hJ : Compensated D (markPart T univ (Ioi 0)
      (scalarRead (backward c (fun _ => 1)) v)) J := by
    rw [driver45 (U := univ) (c := c) (fun _ _ _ h => (h trivial).elim)]
    exact hj
  have hb : ∀ _ : ℝ≥0 × ℝ, ‖(1 : ℝ)‖ ≤ 1 := by simp
  obtain ⟨hm,hz,hc⟩ := jump_true45 (fun _ _ _ h => (h trivial).elim) le_rfl hb
    (ordered_right45 hv) hr hJ
  have hp := stable_sup45 (f := fun _ => 1) le_rfl hb (ordered_right45 hv) hr hj T
  have hboth := g.both (stable_local45 D) hj hz hc h ho
  exact ⟨J,hj,hm,peak45 (F := F) (fun s => (hm.stronglyMeasurable s).measurable) hc hp,
    hboth.1,hboth.2⟩

theorem Run.below45 (g : Run D G r T U c u v ξ X Y)
    (h : Result45 D G r T c u ξ X)
    (hy : StableEvolution D none T c v ν .empty Y) (hr : Root45 P a.val T c v) :
    ∃ A J, Checked45 P F (stable45 D) G r T c u ξ X A ∧
      Domination45 P F (stable45 D) T c v ν X Y J := by
  obtain ⟨A,hA⟩ := g.checked45 h hr
  obtain ⟨J,hJ⟩ := stable_dom45 hy hA.regular g.measures g.fields hr
  exact ⟨A,J,hA,hJ⟩

theorem white_dom45 (g : FreeMass45 P (WhiteRead45 W) T c v ν Y)
    (h : Regular45 P F A (WhiteRead45 W) T c u ξ X)
    (ho : ∀ s ≤ T, under P (X s) (Y s))
    (hv : Ordered45 P T u v) (hr : Root45 P 2 T c v) :
    ∃ J, Domination45 P F (WhiteRead45 W) T c v ν X Y J := by
  obtain ⟨J,hj,_⟩ := g T le_rfl
  have hb : ∀ _ : ℝ≥0 × ℝ, ‖(1 : ℝ)‖ ≤ 1 := by simp
  obtain ⟨hm,hz,hc⟩ := white_true45 (f := fun _ => 1) le_rfl hb (ordered_right45 hv) hr hj
  have hp := white_sup45 (f := fun _ => 1) le_rfl hb (ordered_right45 hv) hr hj T
  have hboth := g.both (white_local45 W) hj hz hc h ho
  exact ⟨J,hj,hm,peak45 (F := F) (fun s => (hm.stronglyMeasurable s).measurable) hc hp,
    hboth.1,hboth.2⟩

end Unified.DotTakeover.L44
