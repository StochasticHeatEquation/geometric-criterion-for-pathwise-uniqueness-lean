import CausalL1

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

open Unified.Stable.Laplace Unified.BridgeScale
variable {w : Measure Stable.Point × Stable.Point → ℝ}

theorem spent_readable (hw : CausalRate w) (α : Stable.Index) :
    Measurable (fun z : Measure Stable.Point × Stable.Point => spent α w z.1 z.2.1) := by
  let U := {z : (Measure Stable.Point × Stable.Point) × Stable.Point | z.2.1 ≤ z.1.2.1}
  have hm : MeasurableSet U := measurableSet_le measurable_snd.fst measurable_fst.snd.fst
  have hh := (cost_cont.measurable.comp
    (hw.measurable.comp (measurable_fst.fst.prodMk measurable_snd))).indicator hm
  convert hh.lintegral_prod_right' (ν := intensity α) using 1
  funext z
  unfold spent
  rw [← lintegral_indicator (measurableSet_le measurable_fst measurable_const)]
  rfl

theorem spent_unchanged (hw : CausalRate w) (α : Stable.Index)
    (ν : Measure Stable.Point) (p q : Stable.Point) (h : q.1 ≤ p.1) :
    spent α w (ν + Measure.dirac p) q.1 = spent α w ν q.1 := by
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_mem (measurableSet_le measurable_fst measurable_const)]
    with b hb
  rw [hw.unchanged ν p b ((show b.1 ≤ q.1 from hb).trans h)]

def capRate (α : Stable.Index) (n : ℕ) (w : Measure Stable.Point × Stable.Point → ℝ)
    (z : Measure Stable.Point × Stable.Point) : ℝ :=
  if z.2.1 ≤ n ∧ spent α w z.1 z.2.1 ≤ n then w z else 0

theorem capRate_causal (hw : CausalRate w) (α : Stable.Index) (n : ℕ) :
    CausalRate (capRate α n w) := by
  refine ⟨?_,?_,?_⟩
  · unfold capRate
    exact Measurable.ite ((measurableSet_le measurable_snd.fst measurable_const).inter
      (measurableSet_le (spent_readable hw α) measurable_const)) hw.measurable measurable_const
  · intro ν p
    unfold capRate
    split
    · exact hw.nn ν p
    · exact le_rfl
  · intro ν p q h
    simp only [capRate,spent_unchanged hw α ν p q h,hw.unchanged ν p q h]

def gateField (α : Stable.Index) (n : ℕ) (H : Ω → ℝ≥0 → ℝ → ℝ) (ω : Ω)
    (t : ℝ≥0) (y : ℝ) := if t ≤ costStop α (driver H) n ω then H ω t y else 0

theorem gateField_read (n : ℕ) (hre : ∀ᵐ ω ∂P, ∀ p, driver H (ω,p) = w (N.N ω,p)) :
    ∀ᵐ ω ∂P, ∀ p, driver (gateField α n H) (ω,p) = capRate α n w (N.N ω,p) := by
  filter_upwards [hre] with ω e p
  have hs : spent α w (N.N ω) p.1 = spent α (driver H) ω p.1 := by
    simp only [spent,e]
  have ht : (p.1 ≤ n ∧ spent α (driver H) ω p.1 ≤ n) ↔ p.1 ≤ costStop α (driver H) n ω :=
    ⟨fun h => costStop_ge h.1 h.2,fun h =>
      ⟨h.trans (costStop_le ..),(spent_mono _ _ _ h).trans (costStop_bound ..)⟩⟩
  simp only [capRate,hs,ht,← e,driver,gateField]
  split <;> simp

theorem causal_stopped (hw : CausalRate w)
    (hre : ∀ᵐ ω ∂P, ∀ p, driver H (ω,p) = w (N.N ω,p))
    (hi : Compensated N (driver H) R) (t : ℝ≥0) (n : ℕ)
    (hg : Measurable G) (hp : ∀ ν, 0 ≤ G ν) (hb : ∀ ν, ‖G ν‖ ≤ C)
    (ho : ∀ᵐ p ∂intensity α, ∀ᵐ ω ∂P, G (N.N ω + Measure.dirac p) ≤ G (N.N ω)) :
    (∫ ω, R (min (costStop α (driver H) n ω) t) ω * G (N.N ω) ∂P) ≤ 0 := by
  let τ := costStop α (driver H) n
  let V := gateField α n H
  have he : driver V = driver H - (Stable.later τ).indicator (driver H) := by
    funext z
    by_cases h : z.2.1 ≤ costStop α (driver H) n z.1 <;>
      simp [driver,V,gateField,Stable.later,indicator,← not_le,h,τ]
  have hj : Compensated N (driver V) (fun s ω => R (min (τ ω) s) ω) := by
    have h := hi.sub (hi.after_stop (costStop_stop hi.predictable α n))
    rw [he]
    convert h using 1
    funext s ω
    simp only [Pi.sub_apply,sub_sub_cancel,τ]
  refine causal_L1 (capRate_causal hw α n) (gateField_read n hre) hj t ?_ hg hp hb ho
  have hne := ENNReal.inv_ne_top.mpr (Unified.BridgeScale.C_pos α).ne'
  have hp' := (one_div_pos.mpr (zero_lt_one.trans α.property.1)).le
  have h (ω : Ω) : amplitudeClock α V 0 t ω ≤ (Unified.BridgeScale.C α)⁻¹ * n := by
    have hh := Local16.recover_clock α hj.predictable t ω
    rw [← hh,he,spent_stop]
    exact mul_le_mul_right ((spent_mono _ _ _ (min_le_left ..)).trans
      (costStop_bound α (driver H) n ω)) _
  refine lt_of_le_of_lt (lintegral_mono (fun ω => ENNReal.rpow_le_rpow (h ω) hp')) ?_
  rw [lintegral_const,measure_univ,mul_one]
  exact ENNReal.rpow_lt_top_of_nonneg hp' (ENNReal.mul_ne_top hne (ENNReal.natCast_ne_top _))

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.spent_readable
#print axioms Unified.Theory12.DC30.spent_readable
#check Unified.Theory12.DC30.spent_unchanged
#print axioms Unified.Theory12.DC30.spent_unchanged
#check Unified.Theory12.DC30.capRate_causal
#print axioms Unified.Theory12.DC30.capRate_causal
#check Unified.Theory12.DC30.gateField_read
#print axioms Unified.Theory12.DC30.gateField_read
#check Unified.Theory12.DC30.causal_stopped
#print axioms Unified.Theory12.DC30.causal_stopped
