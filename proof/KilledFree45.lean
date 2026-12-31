import KilledAt45

/-! The full-line mass, on the original noise and without any
integrability hypothesis on the full-line initial measure. -/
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

def freeTest45 (t : ℝ≥0) (c v : ℝ≥0 → Ω → ℝ → ℝ) :=
  integrand45 t c v (fun _ => 1)

def FreeMass45 (P : Measure Ω) (R : Noise45 Ω) (T : ℝ≥0)
    (c v : ℝ≥0 → Ω → ℝ → ℝ) (ν : Law Ω) (Y : ℝ≥0 → Law Ω) :=
  ∀ t ≤ T, ∃ J, R (freeTest45 t c v) J ∧
    ∀ᵐ ω ∂P, mass Y t ω = ((ν ω).mass : ℝ) + J t ω

def freePath45 (ν : Law Ω) (J : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  ((ν ω).mass : ℝ) + J t ω

theorem heat_one45 (h : s ≤ t) (y : ℝ) : heatTest t (fun _ => 1) (s,y) = 1 := by
  rcases h.eq_or_lt with h|h
  · simp [heatTest,h]
  simp only [heatTest,ite_eq_right h.ne,backwardTest,mul_one]
  exact integral_heatKernel_sub (sub_pos.mpr (NNReal.coe_lt_coe.mpr h)) _

omit m in
theorem freeTest_eq45 {f : ℝ≥0 × ℝ → ℝ} (hf : ∀ s ≤ t, ∀ y, f (s,y) = 1) :
    integrand45 t c v f = freeTest45 t c v := by
  funext s ω y
  by_cases h : s ∈ Ioc 0 t
  · simp [integrand45,freeTest45,h,hf s h.2]
  simp [integrand45,freeTest45,h]

omit [IsProbabilityMeasure P] in
theorem FreeMass45.version (g : FreeMass45 P R T c v ν Y) (hl : Local45 P R)
    (hj : R (freeTest45 T c v) J) (hz : J 0 =ᵐ[P] 0) (ht : t ≤ T) :
    mass Y t =ᵐ[P] freePath45 ν J t := by
  obtain ⟨I,hi,he⟩ := g t ht
  have e : ∀ s ω y, freeTest45 t c v s ω y =
      if s ∈ Ioc 0 t then freeTest45 T c v s ω y else 0 := by
    intro s ω y
    by_cases h : s ∈ Ioc 0 t
    · have h' : s ∈ Ioc 0 T := ⟨h.1,h.2.trans ht⟩
      simp [freeTest45,integrand45,h,h']
    simp [freeTest45,integrand45,h]
  filter_upwards [he,hl (show 0 ≤ t from bot_le) hj hi e,hz] with ω hw hi' h0
  rw [hw,hi',h0,Pi.zero_apply,sub_zero]
  rfl

omit [IsProbabilityMeasure P] in
theorem FreeMass45.both (g : FreeMass45 P R T c v ν Y) (hl : Local45 P R)
    (hj : R (freeTest45 T c v) J) (hz : J 0 =ᵐ[P] 0)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => J s ω))
    (h : Regular45 P F A R T c u ξ X) (ho : ∀ s ≤ T, under P (X s) (Y s)) :
    (∀ s ≤ T, mass Y s =ᵐ[P] freePath45 ν J s) ∧
    (∀ᵐ ω ∂P, IsCadlag (fun s => freePath45 ν J s ω) ∧
      ∀ s ≤ T, regular45 X T s ω ≤ freePath45 ν J s ω) := by
  have hc' : ∀ᵐ ω ∂P, IsCadlag (fun s => freePath45 ν J s ω) :=
    hc.mono fun ω hw => IsCadlag.const.add hw
  refine ⟨fun _ hs => g.version hl hj hz hs,hc'.and (h.below hc' ?_)⟩
  intro s hs
  filter_upwards [g.version hl hj hz hs,ho s hs] with ω he hω
  rw [← he]
  exact ENNReal.toReal_mono (measure_ne_top _ _) (hω univ)

theorem free_stable45 (h : StableEvolution D none T c v ν .empty Y) :
    FreeMass45 P (stable45 D) T c v ν Y := by
  intro t ht
  obtain ⟨J,hj,he⟩ := (h.2.2.2.2.1 t ht).1 (fun _ => 1) measurable_const 1 (by simp)
  have e (s) (hs : s ≤ t) (y) := heat_one45 hs y
  change Compensated D (markPart t univ (Ioi 0)
    (scalarRead (backward c (heatTest t (fun _ => 1))) v)) J at hj
  rw [driver45 (U := univ) (c := c) (fun _ _ _ h => (h trivial).elim),
    freeTest_eq45 e] at hj
  refine ⟨J,hj,?_⟩
  filter_upwards [he] with ω hw
  simpa only [evaluate,pair,givenStart,givenValue,stableTest,startRead,massRead,
    e 0 bot_le,mass_eq45,mass] using hw

end Unified.DotTakeover.L44
