import KilledGlobal45
import SHEUnified.R2.FreeTestComposition

/-! Identify all free tests on a shifted piece on the same white noise.
The initial measure on that piece is the actual state at the cut. -/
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

open Unified.Conv Unified.Couple.Lip
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.Theory11.White43
open scoped Unified.Conv
variable {ν : Law Ω} {I : ℝ × ℝ} [F.IsComplete P] [F.IsRightContinuous]

open Unified.Theory11.Restart43 (heat_translate later_square)
variable {l h : ℝ≥0} {φ : ℝ → ℝ} {J : ℝ≥0 → Ω → ℝ}

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem field_at_cut45 (hT : l+h ≤ T) (hv : Group16Stop.FieldL2 P F T v) :
    Group16Stop.FieldL2 P (restart F l) h (later l v) := by
  refine ⟨Shift.realField (τ := fun _ => l) (isStoppingTime_const F l) hv.pred,?_⟩
  have hs : Square P (l+h) univ v :=
    (white_square45 hv).mono fun _ hw => hw.mono_measure (box_mono hT _)
  filter_upwards [later_square hs] with ω hw
  have he := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  rw [← real_time_strip h,
    (he.prodMap (MeasurableEmbedding.id (α := ℝ))).memLp_map_measure_iff]
  change MemLp (fun p : ℝ≥0 × ℝ => v (l+p.1) ω p.2) 2 (box h univ) at hw
  simpa [Function.comp_def,slice,later] using hw

omit m in
theorem free_shift45 (l t : ℝ≥0) (c v : ℝ≥0 → Ω → ℝ → ℝ) (φ : ℝ → ℝ) :
    Shift.shiftH (fun _ => l) (segment45 l (l+t) c v (heatTest (l+t) φ)) =
      integrand45 t (later l c) (later l v) (heatTest t φ) := by
  funext s ω y
  simp [Shift.shiftH,segment45,integrand45,later,heat_translate]

theorem no_source_white45 (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) (ht : t ≤ T) (hf : BTest φ) :
    ∃ J, WhiteRead45 W (integrand45 t c v (heatTest t φ)) J ∧
      ∀ᵐ ω ∂P, evaluate (Y t) φ ω = startRead ν (heatTest t φ) ω + J t ω := by
  obtain ⟨J,hj,he⟩ := hy.formulas pc hL hc hv ht hf
  have e : onD (spatialDomain none) v = v := by funext s ω y; simp [onD,spatialDomain]
  rw [e] at hj
  refine ⟨J,hj,?_⟩
  simpa [insertStart,impulseRead,Finset.univ_eq_empty,stableTest] using he

theorem free_previous45 (hy : states W T valid_line45 ν (noneInserted F) c v Y)
    (pc : PredictableField F c) (hL : 0 ≤ L) (hc : ∀ s ω y, ‖c s ω y‖ ≤ L)
    (hv : Group16Stop.FieldL2 P F T v) (hl : l ≤ t) (ht : t ≤ T)
    (hf : BTest φ) (hj : WhiteRead45 W (integrand45 t c v (heatTest t φ)) J) :
    ∀ᵐ ω ∂P, massRead (heatTest t φ) l (Y l ω) = startRead ν (heatTest t φ) ω + J l ω := by
  obtain ⟨hm,B,hb⟩ := hf
  let ψ := fun y => heatTest t φ (l,y)
  obtain ⟨hψ,bψ⟩ := free_test_at_cut l t hm hb
  obtain ⟨I,hi,he⟩ := no_source_white45 hy pc hL hc hv (hl.trans ht) (φ := ψ)
    ⟨hψ,B,bψ⟩
  have hz : J 0 =ᵐ[P] 0 := by
    obtain ⟨p,b,rfl⟩ := hj
    exact ae_of_all _ fun ω => by simp [(localIntegral_spec W p b).2.1]
  have e : ∀ q ω y, integrand45 l c v (heatTest l ψ) q ω y =
      if q ∈ Ioc 0 l then integrand45 t c v (heatTest t φ) q ω y else 0 := by
    intro q ω y
    by_cases hq : q ∈ Ioc 0 l
    · have hq' : q ∈ Ioc 0 t := ⟨hq.1,hq.2.trans hl⟩
      simp [integrand45,hq,hq',ψ,free_test_composition hl hm hb hq.2]
    simp [integrand45,hq]
  have heq : startRead ν (heatTest l ψ) = startRead ν (heatTest t φ) := by
    funext ω
    exact integral_congr_ae (ae_of_all _ fun y => free_test_composition hl hm hb bot_le y)
  filter_upwards [he,white_local45 W (show 0 ≤ l from bot_le) hj hi e,hz] with ω hw hi' hz'
  rw [heq,hi',hz',Pi.zero_apply,sub_zero] at hw
  exact hw

end Unified.DotTakeover.L44
