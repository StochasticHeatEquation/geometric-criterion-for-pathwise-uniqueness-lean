import KilledWhite45

/-! Concatenation of cut solutions. No conditional moment estimates or
mass regularization enter the construction of the ordered field. -/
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

variable [F.IsComplete P] [F.IsRightContinuous]
  {w : ℝ≥0 → Ω → ℝ → ℝ} {Z : ℝ≥0 → Law Ω} {l : ℝ≥0}

structure WhitePiece45 (W : WhiteNoise P F) (z : Stage)
    (c v : ℝ≥0 → Ω → ℝ → ℝ) (Y : ℝ≥0 → Law Ω)
    (ξ : Law Ω) (w : ℝ≥0 → Ω → ℝ → ℝ) (Z : ℝ≥0 → Law Ω) : Prop where
  adapted : Adapted (restart F z.cut) Z
  pred : PredictableField (restart F z.cut) w
  fields : Ordered45 P z.length w (later z.cut v)
  measures : ∀ s ≤ z.length, under P (Z s) (Y (z.cut+s))
  starts : Z 0 =ᵐ[P] ξ
  reads : ∀ s ∈ Ioc 0 z.length, ∀ φ : ℝ → ℝ, Measurable φ → (∀ y, ‖φ y‖ ≤ 1) →
    ∃ I, WhiteRead45 (Shift.white W z.cut) (integrand45 s (later z.cut c) w
      ((openInterval z.domain).test Wiener s φ)) I ∧
      ∀ᵐ ω ∂P, evaluate (Z s) φ ω =
        massRead ((openInterval z.domain).test Wiener s φ) 0 (ξ ω) + I s ω

theorem WhitePiece45.support (g : WhitePiece45 W z c v Y ξ w Z)
    (hs : s ∈ Ioc 0 z.length) : onWindow P (Z s) z.domain := by
  refine step_support45 (V := openInterval z.domain)
    (c := later z.cut c) (u := w) (X := Z) (white_local45 (Shift.white W z.cut)) ?_ hs
  intro t ht φ hm hb
  obtain ⟨I,hI,he⟩ := g.reads t ht φ hm hb
  refine ⟨I,hI,?_⟩
  filter_upwards [g.starts,he] with ω hw hh
  rwa [hw]

theorem WhitePiece45.cut (g : WhitePiece45 W z c v Y (X z.cut) w Z) :
    WhiteCut45 W z c (appendAt z.cut u w) (appendAt z.cut X Z) := by
  intro s hs φ hm hb
  obtain ⟨I,hI,he⟩ := g.reads s hs φ hm hb
  let f := (openInterval z.domain).test Wiener s φ
  have e : integrand45 s (later z.cut c) (later z.cut (appendAt z.cut u w)) f =
      integrand45 s (later z.cut c) w f := by
    funext q ω y
    by_cases h : q ∈ Ioc 0 s
    · simp only [integrand45,later,after_cut _ _ _ h.1]
    simp [integrand45,h]
  rw [after_cut z.cut X Z hs.1,earlier X Z (le_refl z.cut)]
  exact ⟨I,e.symm ▸ hI,he⟩

theorem WhiteCut45.earlier (h : z.last ≤ l) (g : WhiteCut45 W z c u X) :
    WhiteCut45 W z c (appendAt l u w) (appendAt l X Z) := by
  intro s hs φ hm hb
  obtain ⟨I,hI,he⟩ := g s hs φ hm hb
  let f := (openInterval z.domain).test Wiener s φ
  have hs' : z.cut+s ≤ l := (add_le_add_right hs.2 _).trans h
  have e : integrand45 s (later z.cut c) (later z.cut (appendAt l u w)) f =
      integrand45 s (later z.cut c) (later z.cut u) f := by
    funext q ω y
    by_cases hq : q ∈ Ioc 0 s
    · simp only [integrand45,later,L44.earlier u w ((add_le_add_right hq.2 _).trans hs')]
    simp [integrand45,hq]
  rw [L44.earlier X Z hs',L44.earlier X Z (le_self_add.trans hs')]
  exact ⟨I,e.symm ▸ hI,he⟩

end Unified.DotTakeover.L44
