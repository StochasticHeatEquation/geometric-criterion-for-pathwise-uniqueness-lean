import CMPhysical
import CMBranchMoments
import Actual.MeasureOrder
import Unified.HeatStart
import Mathlib.MeasureTheory.Measure.Sub

/-! Measurability and physical interpretation of the terminal diagnostics.
Restricting the difference to ordered pairs of positive weight makes it
a genuine nonnegative measure everywhere. A positive mass then implies
the actual order. Infinite fourth moments are explicitly excluded from
success, never silently interpreted as zero by the real integral. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16

attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

def profile (h x k C : ℝ) : Set (FiniteMeasure ℝ) :=
  {μ | ∀ l ∈ Icc h 1, HeatStart.evolve μ (100*l) x ≤ C*l^k}

theorem profile_closed {h : ℝ} (hh : 0 < h) (x k C : ℝ) : IsClosed (profile h x k C) := by
  simp only [profile,ofPred_forall]
  refine isClosed_iInter fun l => isClosed_iInter fun hl => ?_
  have h0 : 0 < 100*l := mul_pos (by norm_num) (hh.trans_le hl.1)
  have hm : Continuous (fun μ => HeatStart.evolve μ (100*l) x) := by
    let g := fun y => heatKernel (100*l) (x-y)
    have hg : Continuous g := (continuous_heatKernel h0).comp (continuous_const.sub continuous_id)
    have hb (y : ℝ) : ‖g y‖ ≤ heatKernel (100*l) 0 := by
      rw [Real.norm_of_nonneg (heatKernel_nonneg _ _)]
      exact heatKernel_le_at_zero h0 _
    exact FiniteMeasure.continuous_integral
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg _ hb)
  exact isClosed_le hm continuous_const

open Classical in
def delta (w : WhiteData → ℝ) (X Y : WhiteData → Strong.State) (a : WhiteData) : Measure ℝ :=
  if 0 < w a ∧ (X a).toMeasure ≤ (Y a).toMeasure then (Y a).toMeasure - (X a).toMeasure else 0

def raw4 (x : ℝ) (D : Measure ℝ) := ∫⁻ y, ‖|y-x|^4‖ₑ ∂D

theorem raw4_meas (x : ℝ) : Measurable (raw4 x) :=
  Measure.measurable_lintegral ((continuous_abs.measurable.comp (measurable_id.sub_const x)).pow_const (4:ℕ)).eNorm

theorem raw4_ok {x : ℝ} {D : Measure ℝ} (hf : raw4 x D ≠ ∞) :
    Integrable (fun y => |y-x|^4) D ∧ fourth x D = (raw4 x D).toReal := by
  have hm : Measurable (fun y => |y-x|^4) := (continuous_abs.measurable.comp (measurable_id.sub_const x)).pow_const _
  refine ⟨⟨hm.aestronglyMeasurable,hasFiniteIntegral_iff_eNorm.mpr
    (lt_top_iff_ne_top.mpr hf)⟩,?_⟩
  unfold fourth raw4
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => by positivity)
    hm.aestronglyMeasurable]
  congr 1
  exact lintegral_congr fun _ => (Real.eNorm_eq_ofReal (by positivity)).symm

def normMass (h a : ℝ) (D : WhiteData → Measure ℝ) (z : WhiteData) :=
  (D z).real univ / h^a

def normFourth (h a x : ℝ) (D : WhiteData → Measure ℝ) (z : WhiteData) :=
  (raw4 x (D z)).toReal / (h^a * h^2)

def failed (h x k C : ℝ) (X : WhiteData → Strong.State) (D : WhiteData → Measure ℝ) :=
  {z | raw4 x (D z) = ∞} ∪ (X ⁻¹' profile h x k C)ᶜ

section
variable {u : MeasurableSpace WhiteData} {w : WhiteData → ℝ}
    {X Y : WhiteData → Strong.State} {D : WhiteData → Measure ℝ}

theorem delta_meas (mw : Measurable[u] w) (mx : Measurable[u] X) (my : Measurable[u] Y) :
    Measurable[u] (delta w X Y) := by
  classical
  have mo : MeasurableSet[u] {z | 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure} :=
    by
      have h1 : MeasurableSet[u] {z | (0:ℝ) < w z} := measurableSet_lt measurable_const mw
      have h2 : MeasurableSet[u] {z | (X z).toMeasure ≤ (Y z).toMeasure} :=
        (mx.prodMk my) Series.measure_order_closed.measurableSet
      exact h1.inter h2
  apply Measure.measurable_of_measurable_coe
  intro S hS
  have hx := (Measure.measurable_coe hS).comp (measurable_subtypeVal.comp mx)
  have hy := (Measure.measurable_coe hS).comp (measurable_subtypeVal.comp my)
  have he : (fun z => delta w X Y z S) =
      (fun z => if 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure then
        (Y z).toMeasure S - (X z).toMeasure S else 0) := by
    funext z
    by_cases h : 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure
    · simp only [delta,ite_eq_left h,Measure.sub_apply hS h.2]
    · simp [delta,h]
  rw [he]
  exact Measurable.ite mo (hy.sub hx) measurable_const

theorem diagnostics {h : ℝ} (hh : 0 < h) (a x k C : ℝ) (mx : Measurable[u] X)
    (md : Measurable[u] D) :
    Measurable[u] (normMass h a D) ∧ Measurable[u] (normFourth h a x D) ∧
      MeasurableSet[u] (failed h x k C X D) :=
  ⟨((Measure.measurable_coe MeasurableSet.univ).comp md).ennreal_toReal.div_const _,
    ((raw4_meas x).comp md).ennreal_toReal.div_const _,
    (((raw4_meas x).comp md) (measurableSet_singleton ∞)).union
      (mx (profile_closed hh x k C).measurableSet).compl⟩

theorem selected {h δ B : ℝ} (hh : 0 < h) (hd : 0 < δ) (hb : 0 ≤ B)
    (A a x k C : ℝ) (w : WhiteData → ℝ) (X Y : WhiteData → Strong.State) (z : WhiteData)
    (hz : z ∈ good (normMass h a (delta w X Y)) (normFourth h a x (delta w X Y))
      (failed h x k C X (delta w X Y)) δ A B) :
    let η := (Y z).toMeasure - (X z).toMeasure
    0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure ∧
      η + (X z).toMeasure = (Y z).toMeasure ∧
      0 < η.real univ ∧ h^a*δ ≤ η.real univ ∧ η.real univ ≤ h^a*A ∧
      Integrable (fun y => |y-x|^4) η ∧
      (η.real univ)⁻¹ * fourth x η ≤ (B/δ)*h^2 ∧ X z ∈ profile h x k C := by
  classical
  obtain ⟨hl,hu,hj,hf⟩ := hz
  have h0 := Real.rpow_pos_of_pos hh a
  have ho : 0 < w z ∧ (X z).toMeasure ≤ (Y z).toMeasure := by
    by_contra hh'
    have he : normMass h a (delta w X Y) z = 0 := by simp [normMass,delta,hh']
    exact hd.not_ge (hl.trans_eq he)
  let η := (Y z).toMeasure - (X z).toMeasure
  have he : delta w X Y z = η := by simp [delta,η,ho]
  have hi : raw4 x η ≠ ∞ := by
    intro e
    exact hf (Or.inl (show raw4 x (delta w X Y z) = ∞ by rw [he]; exact e))
  have hpr : X z ∈ profile h x k C := by
    by_contra h
    exact hf (Or.inr h)
  simp only [normMass,normFourth,he] at hl hu hj
  have h₁ := (le_div_iff₀ h0).mp hl
  have h₂ := (div_le_iff₀ h0).mp hu
  have h₃ := (div_le_iff₀ (by positivity : 0 < h^a*h^2)).mp hj
  have hp := (mul_pos hd h0).trans_le h₁
  obtain ⟨hf',he'⟩ := raw4_ok hi
  refine ⟨ho.1,ho.2,Measure.sub_add_cancel_of_le ho.2,hp,by rwa [mul_comm],
    by rw [mul_comm]; exact h₂,hf',?_,hpr⟩
  change (η.real univ)⁻¹ * fourth x η ≤ _
  rw [he',inv_mul_le_iff₀ hp]
  refine h₃.trans ?_
  calc
    _ = δ*h^a*(B/δ*h^2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (by positivity)
end

end DotCM.Mix
#check @DotCM.Mix.profile_closed
#print axioms DotCM.Mix.profile_closed
#check @DotCM.Mix.raw4_meas
#print axioms DotCM.Mix.raw4_meas
#check @DotCM.Mix.raw4_ok
#print axioms DotCM.Mix.raw4_ok
#check @DotCM.Mix.delta_meas
#print axioms DotCM.Mix.delta_meas
#check @DotCM.Mix.diagnostics
#print axioms DotCM.Mix.diagnostics
#check @DotCM.Mix.selected
#print axioms DotCM.Mix.selected
