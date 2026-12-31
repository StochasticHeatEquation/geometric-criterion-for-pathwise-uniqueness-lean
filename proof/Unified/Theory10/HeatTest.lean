import Unified.Theory10.Choice
import Unified.BridgeTesting
import Unified.HeatStart
import Mathlib.Probability.Kernel.MeasurableIntegral

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T S : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M R : ℝ} (hm : 0 < M)
open SheTheorem Unified.Conv Unified.Couple.Lip
open scoped Unified.Conv
variable {u v c : ℝ≥0 → Ω → ℝ → ℝ} {τ : Ω → WithTop ℝ≥0}
variable {L : ℝ} (A : Heat) (hc : Multiplier F U c L) [F.IsComplete P] [F.IsRightContinuous]
    {G : Ω → ℝ × ℝ → ℝ}
variable {φ : ℝ → ℝ} {B : ℝ} {f : ℝ≥0 × ℝ → ℝ}

/-- The lag-zero term acts on the terminal measure by the identity. -/
def heatTest (S : ℝ≥0) (φ : ℝ → ℝ) (p : ℝ≥0 × ℝ) : ℝ :=
  if p.1 = S then φ p.2 else backwardTest S φ p

theorem heatTest_meas (S : ℝ≥0) (hφ : Measurable φ) :
    Measurable (heatTest S φ) :=
  Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    (hφ.comp measurable_snd) (backwardTest_measurable S hφ)

theorem heatTest_bound (S : ℝ≥0) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B)
    (p : ℝ≥0 × ℝ) : ‖heatTest S φ p‖ ≤ B := by
  unfold heatTest
  split
  · exact hB _
  exact backwardTest_bound S hφ hB p

def massRead (f : ℝ≥0 × ℝ → ℝ) (s : ℝ≥0) (μ : FiniteMeasure ℝ) :=
  ∫ y, f (s,y) ∂μ.toMeasure

theorem massRead_mem (hf : Measurable f) (hb : ∀ p, ‖f p‖ ≤ B)
    (s : ℝ≥0) (μ : FiniteMeasure ℝ) :
    Integrable (fun y => f (s,y)) μ.toMeasure :=
  (integrable_const B).mono' (hf.comp measurable_prodMk_left).aestronglyMeasurable
    (ae_of_all _ fun y => hb (s,y))

theorem massRead_now (S : ℝ≥0) (φ : ℝ → ℝ) (μ : FiniteMeasure ℝ) :
    massRead (heatTest S φ) S μ = ∫ y, φ y ∂μ.toMeasure := by
  simp [massRead,heatTest]

theorem massRead_heat (h : S < T) (hφ : Measurable φ) (hB : ∀ x, ‖φ x‖ ≤ B)
    (μ : FiniteMeasure ℝ) :
    massRead (heatTest T φ) S μ = ∫ x, HeatStart.evolve μ ((T:ℝ) - S) x * φ x := by
  have ht := sub_pos.mpr (NNReal.coe_lt_coe.mpr h)
  have hi := (HeatStart.product_integrable μ ht).mul_bdd
    (hφ.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun p => hB p.1)
  simp only [HeatStart.evolve,← integral_mul_const]
  rw [integral_integral_swap (f := fun x y => heatKernel ((T:ℝ) - S) (x-y) * φ x) hi]
  apply integral_congr_ae
  filter_upwards with y
  simp only [heatTest,ite_eq_right h.ne,backwardTest]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp; rw [← neg_sub x y,heatKernel_neg])

def realBasis : HilbertBasis Unit ℝ ℝ := (OrthonormalBasis.singleton Unit ℝ).toHilbertBasis

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem real_jump {V : Set ℝ} (hv : V ⊆ Ioi 0) {I : ℝ≥0 → Ω → ℝ}
    (h : Jump realBasis D (stateRead (backward c f) u) 0 S (bandSet U V) I) :
    Compensated D (markPart S U V (scalarRead (backward c f) u)) I := by
  have he := read_jump D realBasis hv h ()
  have hr (x : ℝ) : ⟪realBasis (),x⟫ = x := by
    simp only [realBasis,OrthonormalBasis.coe_toHilbertBasis,OrthonormalBasis.singleton_apply]
    exact mul_one x
  have eq : coordTest realBasis (stateRead (backward c f) u) () =
      scalarRead (backward c f) u := by
    funext ω p
    exact hr _
  rw [eq] at he
  simpa only [hr] using he

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem drift_read_meas {H : ℝ≥0 → Ω → ℝ → ℝ} (h : Pred F H) (a : Index)
    (S : ℝ≥0) (M : ℝ) (hu : MeasurableSet U) :
    Measurable[F S] (vectorDrift a S U M H) := by
  let : MeasurableSpace Ω := F S
  let r (s : ℝ≥0) : Iic S := ⟨min s S,min_le_right s S⟩
  have hr : Measurable r := (measurable_id.min measurable_const).subtype_mk
  have hp : @Measurable (Ω × ℝ≥0 × ℝ) (ℝ≥0 × Ω) _ F.predictable
      (fun p => ((r p.2.1).val,p.1)) :=
    (measurable_inclusion_predictable (𝓕 := F) (i := S)).comp
      ((hr.comp measurable_snd.fst).prodMk measurable_fst)
  have hx : Measurable (fun p : Ω × ℝ≥0 × ℝ => H (r p.2.1) p.1 p.2.2) :=
    Measurable.comp h (hp.prodMk measurable_snd.snd)
  have he : (fun ω => ∫ p, vecTest H ω p ∂box S U) =
      fun ω => ∫ p, H (r p.1) ω p.2 ∂box S U := by
    funext ω
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (measurableSet_Ioc.prod hu)] with p hp'
    simp [r,vecTest,min_eq_left hp'.1.2]
  unfold vectorDrift
  have hread : Measurable (fun ω => ∫ p, vecTest H ω p ∂box S U) := by
    rw [he]
    exact (hx.stronglyMeasurable.integral_prod_right' (ν := box S U)).measurable
  exact (measurable_const (a := ∫ z in Ioi M, z ∂marks a)).mul hread

end Unified.Theory10
