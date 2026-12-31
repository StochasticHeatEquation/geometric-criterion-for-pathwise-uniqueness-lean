import Unified.Theory15.UnitEvent14
import Unified.Theory15.UnitCompare14

noncomputable section
open MeasureTheory Filter Set TopologicalSpace Topology SheTheorem
open scoped NNReal ENNReal
open SHEClosed.Weighted (unitBox bridge factor heat_slice)
namespace Unified.Theory15.UnitNoise14
open Unified.Theory15.AfterCut
open Unified.Tail
open scoped Unified.Conv

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {H : ℝ≥0 → Ω → ℝ → ℝ} {a : ℝ} {G : Set Ω}

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {W : WhiteNoise P F} {δ : Stable.Index} {D : Stable.MarkedPRM δ P F}
    {M N : ℝ≥0 → Ω → V}


open Unified.Local16.ClockRoot (Driver)

variable {d : Driver P F a} {U U' : ℝ≥0 → Ω → ℝ → V}


def Bounds (P : Measure Ω) (G : Set Ω) (a : ℝ) (H : ℝ≥0 → Ω → ℝ → ℝ)
    (M : ℝ≥0 → Ω → V) : Prop :=
  (∫⁻ ω in G, eLpNorm (output M ω) 2 unitBox ∂P) ≤
    firstC a * (∫⁻ ω in G, charge a H ω ∂P) ∧
  firstC a * (∫⁻ ω in G, charge a H ω ∂P) ≤
    (firstC a * compareC a) * (∫⁻ ω in G, two H ω ∂P)

structure Convolution (d : Driver P F a) (H : ℝ≥0 → Ω → ℝ → ℝ) (M : ℝ≥0 → Ω → V) : Prop where
  pred : Tail.Pred F (input H)
  finite : ∀ᵐ ω ∂P, Tail.clock a 0 1 (input H) ω ≠ ∞
  actual : Realizes d (input H) M
  test : Tests d H M
  causal : ∀ v ω y, ⇑(input H v ω y) =ᵐ[Q] kernelField H v ω y
  readable : Measurable (fun q : Ω × ℝ × ℝ => physical M q.1 q.2)
  section_eq : ∀ ω, output M ω =ᵐ[Q] ⇑(M 1 ω)
  integrable : Integrable (M 1) P
  finite_constants : firstC a ≠ ∞ ∧ firstC a * compareC a ≠ ∞
  estimate : ∀ G, MeasurableSet[F 0] G → Bounds P G a H M

theorem construct (d : Driver P F a) (hp : Tail.Pred F H)
    (hf : (∫⁻ ω, charge a H ω ∂P) ≠ ∞) :
    ∃ M, Convolution d H M := by
  obtain ⟨ha,ha'⟩ := range_index d
  have p := (inputs hp).2.1
  have f := ready hp (zero_lt_one.trans ha) hf
  obtain ⟨M,j⟩ := realize d p f
  have hc := (compareC_spec ha ha').1
  refine ⟨M,p,f,j,j.tests p f,input_ae H,physical_meas j.adapted,output_ae M,
    j.integrable hp hf,⟨firstC_finite _,ENNReal.mul_ne_top (firstC_finite _) hc⟩,?_⟩
  intro G hG
  constructor
  · simp_rw [output_norm]
    exact j.estimate hp hG
  · rw [mul_assoc]
    exact mul_le_mul_right (charge_le_two ha ha' G) _

theorem Convolution.global_bounds (j : Convolution d H M) :
    (∫⁻ ω, eLpNorm (output M ω) 2 unitBox ∂P) ≤
      firstC a * (∫⁻ ω, charge a H ω ∂P) ∧
    firstC a * (∫⁻ ω, charge a H ω ∂P) ≤
      (firstC a * compareC a) * (∫⁻ ω, two H ω ∂P) := by
  simpa only [Bounds,Measure.restrict_univ] using j.estimate univ MeasurableSet.univ

theorem construct_event (d : Driver P F a) (hp : Tail.Pred F H)
    (hG : MeasurableSet[F 0] G) (hf : (∫⁻ ω in G, charge a H ω ∂P) ≠ ∞) :
    ∃ N, Convolution d (onEvent G H) N ∧
      (∫⁻ ω, eLpNorm (output N ω) 2 unitBox ∂P) ≤
        firstC a * (∫⁻ ω in G, charge a H ω ∂P) ∧
      firstC a * (∫⁻ ω in G, charge a H ω ∂P) ≤
        (firstC a * compareC a) * (∫⁻ ω in G, two H ω ∂P) := by
  have hm : MeasurableSet G := F.le 0 _ hG
  have hc : (∫⁻ ω, charge a (onEvent G H) ω ∂P) = ∫⁻ ω in G, charge a H ω ∂P := by
    rw [event_charge,lintegral_indicator hm]
  have ht : (∫⁻ ω, two (onEvent G H) ω ∂P) = ∫⁻ ω in G, two H ω ∂P := by
    rw [event_two,lintegral_indicator hm]
  obtain ⟨N,k⟩ := construct d (event_pred hp hG) (by rw [hc]; exact hf)
  exact ⟨N,k,by simpa only [hc,ht] using k.global_bounds⟩

theorem Convolution.restrict (j : Convolution d H M) (hG : MeasurableSet[F 0] G)
    (k : Convolution d (onEvent G H) N) :
    ∀ᵐ ω ∂P, ∀ t, N t ω = G.indicator (M t) ω :=
  j.actual.event hG k.actual

theorem Convolution.agrees_unweighted (j : Convolution d H M)
    (hp : Tail.Pred F H) (fr : ∀ᵐ ω ∂P, Tail.clock a 0 1 (raw H) ω ≠ ∞)
    (k : Realizes d (raw H) N) :
    ∀ᵐ ω ∂P, physical M ω =ᵐ[Q] ⇑(N 1 ω) :=
  physical_raw hp fr j.finite j.actual k


end Unified.Theory15.UnitNoise14
