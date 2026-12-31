import L43.Read
import L43.Project
import Unified.Theory10.InsertRelease
import Unified.Theory07.Wiener

/-! Every deterministic prefix keeps its own physical compensated convolution.
Only the lower mark endpoint moves. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11
open Unified.Stable Unified.Tail SheTheorem Unified.Conv Unified.Couple.Lip
open Unified.Theory10
open scoped Unified.Conv
set_option maxHeartbeats 900000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M) {ε : ℕ → ℝ}
    {u v c : ℝ≥0 → Ω → ℝ → ℝ} {H : ℕ → ℝ≥0 → Ω → ℝ → ℝ}
    {L : ℝ} (A : Heat) (hc : Multiplier F U c L)
    {G : Ω → ℝ × ℝ → ℝ}

open Unified.Theory07.Killing
variable [F.IsComplete P] [F.IsRightContinuous]

/-- The same field at every observation horizon, with a strict lower cutoff.
At zero this is exactly the equation component of Theory10.Capped. -/
def BandEquation (A : Heat) (T : ℝ≥0) (U : Set ℝ) (δ M : ℝ)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  ∀ S ≤ T, ∃ J, Jump Conv.basis D (drive A S c u) 0 S (bandSet U (Ioc δ M)) J ∧
    ∀ᵐ ω ∂P, ∀ᵐ p ∂Clock.spaceTime S,
      slice u ω p = G ω p + (J S ω - vectorDrift a S U M (drive A S c u) ω : Space) p

include hu hb hm hc in
theorem killed_capped_equation (hp : ∀ j, 0 ≤ ε j)
    (he : Tendsto ε atTop (𝓝 0)) (hh : FieldLimit F P T H u)
    (hbnd : ∀ j, BandEquation D A T U (ε j) M c (H j) G) :
    Capped D A T U M c u G := by
  refine ⟨hh.target,hh.finite,?_⟩
  intro S hS
  choose J hj hj' using fun j => hbnd j S hS
  have hpred := drive_pred A hc hh.target S
  have hs := jump_clock hu hb a (drive_supp A hc S u) (drive_mem hu A hc hh.target hh.finite hS)
  obtain ⟨X,hx⟩ := jump_exists Conv.basis D hpred
    (show MeasurableSet (bandSet U (Ioc 0 M)) from measurable_snd (hu.prod measurableSet_Ioc)) hs
  refine ⟨X,hx,?_⟩
  exact BandClosure.weak_read
    (Y := fun j ω => J j S ω - vectorDrift a S U M (drive A S c (H j)) ω)
    (Z := fun ω => X S ω - vectorDrift a S U M (drive A S c u) ω)
    hS hh hj' (BandClosure.corrected_limit D hu hb hm A hc hS hh hp he hj hx)

variable (V : Theory10.Window) {n : ℕ}
    {ξ : Ω → FiniteMeasure ℝ} {I : Inserts F n}

include hu hb hm hc in
theorem killed_insert_band_closure
    (hp : ∀ j, 0 < ε j) (he : Tendsto ε atTop (𝓝 0))
    (hh : FieldLimit F P T H u)
    (h : ∀ j, BandEquation D (V.pathDensity Wiener Wiener_brownian).heat T U (ε j) M c (H j)
      (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener))) :
    Capped D (V.pathDensity Wiener Wiener_brownian).heat T U M c u
      (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener)) :=
  killed_capped_equation D hu hb hm _ hc (fun j => (hp j).le) he hh h

/-- The sequence may vary with the integer cap, and need not be monotone. -/
def FromBands (A : Heat) (T : ℝ≥0) (U : Set ℝ)
    (c : ℝ≥0 → Ω → ℝ → ℝ) (H : ℕ → ℝ≥0 → Ω → ℝ → ℝ)
    (G : Ω → ℝ × ℝ → ℝ) : Prop :=
  ∀ i : ℕ, ∃ ε : ℕ → ℝ, ∃ X : ℕ → ℝ≥0 → Ω → ℝ → ℝ,
    (∀ j, 0 < ε j) ∧ Tendsto ε atTop (𝓝 0) ∧ FieldLimit F P T X (H i) ∧
    ∀ j, BandEquation D A T U (ε j) (i+1 : ℝ) c (X j) G

include hu hb hc in
theorem caps_of_bands (h : FromBands D A T U c H G) :
    ∀ i : ℕ, Capped D A T U (i+1 : ℝ) c (H i) G := by
  intro i
  obtain ⟨_,_,hp,he,hh,hbnd⟩ := h i
  exact killed_capped_equation D hu hb (by positivity) A hc (fun j => (hp j).le) he hh hbnd

include hu hb hc in
theorem killed_insert_all_caps
    (h : FromBands D (V.pathDensity Wiener Wiener_brownian).heat T U c H
      (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener))) :
    ∀ i : ℕ, Capped D (V.pathDensity Wiener Wiener_brownian).heat T U (i+1 : ℝ) c (H i)
      (beforeInput I (V.initial Wiener ξ) (V.impulse Wiener)) :=
  caps_of_bands D hu hb _ hc h

end Unified.Theory11

#print axioms Unified.Theory11.killed_capped_equation
#print axioms Unified.Theory11.killed_insert_band_closure
#print axioms Unified.Theory11.killed_insert_all_caps
