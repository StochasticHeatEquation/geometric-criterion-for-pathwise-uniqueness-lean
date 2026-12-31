import KilledBridge45

/-! Physical equations on the original absolute-time finite schedule.
The current support follows by testing the complement of the window.
No support condition on the solution at positive times is needed. -/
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

omit [IsProbabilityMeasure P] in
theorem step_support45 {l r : ℝ≥0} {V : Window} (hl : Local45 P R)
    (he : Step45 P R c u X l r V) (hs : s ∈ Ioc l r) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(X s ω).toMeasure, x ∈ V.V := by
  let B := V.Vᶜ
  have hB := V.opened.measurableSet.compl
  obtain ⟨J,hj,e⟩ := he s hs (oneSet B)
    (measurable_const.indicator hB) (by
      intro x
      simp only [oneSet,indicator,Pi.one_apply]
      split <;> simp)
  have hz : V.test Wiener s (oneSet B) = 0 := V.outside_test Wiener s
  have heq : segment45 l s c u (V.test Wiener s (oneSet B)) = 0 := by
    funext q ω x
    simp [segment45,hz]
  rw [heq] at hj
  have hzero := hl (le_refl s) hj hj (by intro q ω x; simp)
  filter_upwards [e,hzero] with ω hw h0
  rw [hz,h0,sub_self] at hw
  simp only [evaluate,pair,oneSet,B,integral_indicator_one hB,Measure.real,
    massRead,Pi.zero_apply,integral_zero,add_zero] at hw
  exact ae_iff.mpr ((ENNReal.toReal_eq_zero_iff _).mp hw |>.resolve_right (measure_ne_top _ _))

def Tests45 (P : Measure Ω) (R : Noise45 Ω) (r : List Stage)
    (c u : ℝ≥0 → Ω → ℝ → ℝ) (X : ℝ≥0 → Law Ω) :=
  ∀ z ∈ r, Step45 P R c u X z.cut z.last (openInterval z.domain)

omit [IsProbabilityMeasure P] in
theorem Plan.step_support45 (hp : Plan G r T)
    (hl : Local45 P R) (he : Tests45 P R r c u X)
    (hs : 0 < s) (ht : s ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(X s ω).toMeasure, (s,x) ∈ G := by
  induction hp with
  | start => exact (hs.not_ge ht).elim
  | @next r z hp _ fit ih =>
    rcases lt_or_ge z.cut s with h|h
    · have h' : s ∈ Ioc z.cut z.last := ⟨h,ht⟩
      filter_upwards [L44.step_support45 hl (he z List.mem_cons_self) h'] with ω hw
      exact hw.mono fun x hx => (fit.inside _ h' x).mpr hx
    exact ih (fun j hj => he j (List.mem_cons_of_mem _ hj)) h

omit [IsProbabilityMeasure P] in
theorem Plan.steps45 (hp : Plan G r T) (he : Tests45 P R r c u X)
    (hf : ∀ z ∈ r, A.Flat z.cut z.last (openInterval z.domain)) :
    Stages45 P A R c u X T := by
  induction hp with
  | start => exact .start
  | @next r z hp _ _ ih =>
    exact .next (ih (fun j hj => he j (List.mem_cons_of_mem _ hj))
      (fun j hj => hf j (List.mem_cons_of_mem _ hj))) le_self_add
      (hf z List.mem_cons_self) (he z List.mem_cons_self)

omit [IsProbabilityMeasure P] in
theorem Plan.assemble45 (hp : Plan G r T) (hA : CalendarOf45 A G r T)
    (hl : Local45 P R) (he : Tests45 P R r c u X)
    (hx : Measurable[F 0] ξ) (ha : Adapted F X) (h0 : X 0 =ᵐ[P] ξ)
    (hs : ∀ᵐ ω ∂P, ∀ᵐ x ∂(ξ ω).toMeasure, ((0:ℝ≥0),x) ∈ G) :
    Assembled45 P F A R T c u ξ X := by
  refine ⟨hx,ha,h0,?_,hp.steps45 he hA.pieces⟩
  intro q hq
  rcases eq_or_lt_of_le (show 0 ≤ q from bot_le) with h|h
  · subst q
    filter_upwards [hs,h0] with ω hw hω
    rw [hω]
    exact hw.mono fun x e => hA.initial x e
  filter_upwards [hp.step_support45 hl he h hq] with ω hw
  exact hw.mono fun x e => (hA.agrees h hq x).mpr e

end Unified.DotTakeover.L44
