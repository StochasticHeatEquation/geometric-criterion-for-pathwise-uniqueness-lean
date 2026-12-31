import KilledSolved45

/-! Original-graph versions of the deterministic-time conditional
identities. The preceding measure may be random even at time zero. -/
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

namespace Checked45
variable (g : Checked45 P F R G r T c u ξ X A)
include g

omit [IsProbabilityMeasure P] in
theorem supported (hs : s ≤ T) :
    ∀ᵐ ω ∂P, ∀ᵐ x ∂(X s ω).toMeasure, (s,x) ∈ G := by
  rcases eq_or_lt_of_le (show 0 ≤ s from bot_le) with h|h
  · subst s
    filter_upwards [g.start,g.equation.initial] with ω hw he
    rwa [he]
  filter_upwards [g.equation.support s hs] with ω hw
  exact hw.mono fun x e => (g.schedule.agrees h hs x).mp e

omit [IsProbabilityMeasure P] in
theorem active (ht : t ≤ T) (q : ℝ≥0) (ω : Ω) (y : ℝ) (hy : (q,y) ∉ G) :
    integrand45 t c u (A.weight t) q ω y = 0 := by
  by_cases h : q ∈ Ioc 0 t
  · exact g.regular.supported t q ω y (mt (g.schedule.agrees h.1 (h.2.trans ht) y).mp hy)
  simp [integrand45,h]

omit [IsProbabilityMeasure P] in
theorem initial :
    regular45 X T 0 =ᵐ[P] fun ω => ((ξ ω).mass : ℝ) := by
  filter_upwards [g.regular.version 0 bot_le,g.equation.initial] with ω hv he
  rw [← hv,mass,he]

omit [IsProbabilityMeasure P] in
theorem integrable : Integrable (fun ω => ((ξ ω).mass : ℝ)) P :=
  (g.regular.massVersionSuper.integrable 0).congr g.initial

omit [IsProbabilityMeasure P] in
theorem conditional (hs : s ≤ t) (ht : t ≤ T) :
    P[regular45 X T t | F s] =ᵐ[P] (fun ω =>
      ∫ x, survive45 G s t x ∂(X s ω).toMeasure) := by
  refine (g.regular.conditional45 hs ht).trans ?_
  filter_upwards [g.supported (hs.trans ht)] with ω hw
  exact (g.schedule.reads hs ht (X s ω) hw).1

omit [IsProbabilityMeasure P] in
theorem survival (ht : t ≤ T) :
    P[regular45 X T t | F 0] =ᵐ[P] (fun ω =>
      ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ G} ∂(ξ ω).toMeasure) := by
  refine (condExp_congr_ae (g.regular.version t ht).symm).trans
    ((g.regular.survival t ht).trans ?_)
  filter_upwards [g.start] with ω hw
  exact integral_congr_ae (hw.mono fun x e => g.schedule.survives ht e)

theorem loss (hs : s ≤ t) (ht : t ≤ T) :
    P[regular45 X T s - regular45 X T t | F s] =ᵐ[P]
      fun ω => ∫ x, exit45 G s t x ∂(X s ω).toMeasure := by
  have h := g.regular.massVersionSuper
  refine (condExp_sub (h.integrable s) (h.integrable t) (F s)).trans ?_
  rw [condExp_of_stronglyMeasurable (F.le s) (h.stronglyMeasurable s) (h.integrable s)]
  filter_upwards [g.supported (hs.trans ht),g.regular.conditional45 hs ht,
    g.regular.version s (hs.trans ht)] with ω hw hq he
  rw [Pi.sub_apply,hq,← he]
  exact (g.schedule.reads hs ht (X s ω) hw).2

theorem loss_start (ht : t ≤ T) :
    P[(fun ω => ((ξ ω).mass : ℝ)) - regular45 X T t | F 0] =ᵐ[P]
      fun ω => ∫ x, exit45 G 0 t x ∂(ξ ω).toMeasure := by
  have he : (fun ω => ((ξ ω).mass : ℝ)) - regular45 X T t =ᵐ[P]
      regular45 X T 0 - regular45 X T t := g.initial.symm.sub EventuallyEq.rfl
  refine (condExp_congr_ae he).trans ((g.loss (s := 0) bot_le ht).trans ?_)
  filter_upwards [g.equation.initial] with ω hw
  rw [hw]

theorem lost_mass (hs : s ≤ t) (ht : t ≤ T) :
    (∫ ω, regular45 X T s ω ∂P) - (∫ ω, regular45 X T t ω ∂P) =
      ∫ ω, ∫ x, exit45 G s t x ∂(X s ω).toMeasure ∂P := by
  have h := g.regular.massVersionSuper
  rw [← integral_congr_ae (g.loss hs ht),integral_condExp (F.le s)]
  exact (integral_sub (h.integrable s) (h.integrable t)).symm

theorem mean (ht : t ≤ T) :
    (∫ ω, regular45 X T t ω ∂P) =
      ∫ ω, ∫ x, Wiener.real {w : Traj | ∀ q ≤ t, (q,x+w q) ∈ G} ∂(ξ ω).toMeasure ∂P := by
  rw [← integral_congr_ae (g.survival ht),integral_condExp (F.le 0)]

end Checked45
end Unified.DotTakeover.L44
