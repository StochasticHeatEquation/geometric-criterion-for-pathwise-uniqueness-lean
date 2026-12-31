import ScoreMecke
import ReadLeft

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

open Unified.Stable
variable [F.IsComplete P] [F.IsRightContinuous] {α : Stable.Index} {N : MarkedPRM α P F}
    {I : Finset ℤ} {M : Model I} {x : Ω → State I} {s t T : ℝ≥0}
    {X Y : Ω → Unified.Theory11.Path I} {r : Ω → ℝ≥0} {K : ℝ} {S : Strip} {k : ℕ}

open Unified.Local16 (driver canonical_l1 cost_cover)
variable {b a : State I} {R : ℝ≥0 → Ω → ℝ} {H : Ω → ℝ≥0 → ℝ → ℝ}
    {G : Measure Stable.Point → ℝ} {C : ℝ}

variable {w : Measure Stable.Point × Stable.Point → ℝ}

def rateClip (w : Measure Stable.Point × Stable.Point → ℝ) (t : ℝ≥0) (k : ℕ)
    (z : Measure Stable.Point × Stable.Point) : ℝ :=
  {p : Stable.Point | p.1 ≤ t}.indicator (fun p =>
    max (-(k:ℝ)) (min (k:ℝ) (w (z.1,p)))) z.2

theorem rateClip_causal (hw : CausalRate w) (t : ℝ≥0) (k : ℕ) :
    CausalRate (rateClip w t k) ∧ ∀ ν p, ‖rateClip w t k (ν,p)‖ ≤ (k:ℝ) := by
  have hx (ν : Measure Stable.Point) (p : Stable.Point) :
      rateClip w t k (ν,p) ∈ Icc 0 (k:ℝ) := by
    by_cases h : p.1 ≤ t
    · simp only [rateClip,indicator_of_mem (show p ∈ {p : Stable.Point | p.1 ≤ t} from h)]
      exact ⟨le_max_of_le_right (le_min (Nat.cast_nonneg _) (hw.nn _ _)),
        max_le ((neg_nonpos.mpr (Nat.cast_nonneg _)).trans (Nat.cast_nonneg _)) (min_le_left ..)⟩
    · simp [rateClip,h]
  refine ⟨⟨?_,fun ν p => (hx ν p).1,?_⟩,?_⟩
  · change Measurable (fun z : Measure Stable.Point × Stable.Point =>
      if z.2.1 ≤ t then max (-(k:ℝ)) (min (k:ℝ) (w z)) else 0)
    exact Measurable.ite (measurableSet_le measurable_snd.fst measurable_const)
      (measurable_const.max (measurable_const.min hw.measurable)) measurable_const
  · intro ν p q hq
    by_cases h : q.1 ≤ t <;> simp [rateClip,h,hw.unchanged ν p q hq]
  · intro ν p
    rw [Real.norm_of_nonneg (hx ν p).1]
    exact (hx ν p).2

theorem causal_L1 (hw : CausalRate w)
    (hre : ∀ᵐ ω ∂P, ∀ p, driver H (ω,p) = w (N.N ω,p))
    (hi : Compensated N (driver H) R) (t : ℝ≥0)
    (ht : (∫⁻ ω, amplitudeClock α H 0 t ω ^ (1/α.val) ∂P) < ∞)
    (hg : Measurable G) (hp : ∀ ν, 0 ≤ G ν) (hb : ∀ ν, ‖G ν‖ ≤ C)
    (ho : ∀ᵐ p ∂intensity α, ∀ᵐ ω ∂P, G (N.N ω + Measure.dirac p) ≤ G (N.N ω)) :
    (∫ ω, R t ω * G (N.N ω) ∂P) ≤ 0 := by
  let u := trunc (exhaustion α) Nat.cast (driver H)
  have hu : Stable.Approx α F (driver H) u := canonical hi.predictable α
  have hx (n) : Integrable (N.value (u n) t) P := Laplace.value_int N (hu.finite n) t
  have hn : Measurable N.N := Measure.measurable_of_measurable_coe _ N.eval
  refine pass_L1 hx ((Local16.driver_adapted hi t).mono (F.le t) le_rfl) (hg.comp hn)
    (fun ω => hb (N.N ω)) (canonical_l1 hi t ht) ?_
  intro n
  have he := rateClip_causal hw t n
  refine causal_mecke N (exhaustion α n) he.1 he.2 (hx n) ?_ hg hp hb ho
  filter_upwards [hre] with ω e
  have h : MeasurableSet {p : Stable.Point | p.1 ≤ t} :=
    measurableSet_le measurable_fst measurable_const
  unfold MarkedPRM.value raw u trunc DotCM.Cells.mass rateClip
  simp only [e,setIntegral_indicator (exhaustion α n).measurable,setIntegral_indicator h,inter_comm]

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.rateClip_causal
#print axioms Unified.Theory12.DC30.rateClip_causal
#check Unified.Theory12.DC30.causal_L1
#print axioms Unified.Theory12.DC30.causal_L1
