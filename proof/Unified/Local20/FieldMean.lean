import Unified.Local20.SectionCenter
import Unified.Local20.Carrier
import Unified.Local20.Rectangle
import Unified.Local20.InitialHeat
import Unified.FlowMeasurable

/-! Conditional expectation for the actual field on the comparison rectangle.
The Ω-null set can depend on the space-time point. -/
open MeasureTheory Set Filter
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Local20
open scoped Unified.Conv
variable {Ω : Type*} {m₀ : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} {F : Filtration ℝ≥0 m} {V H : Ω → Field}
    {S : Ω → Hilbert} {M : ℝ≥0 → Ω → Hilbert}

def initialField (ξ : Ω → FiniteMeasure ℝ) (ω : Ω) (p : ℝ × ℝ) :=
  HeatStart.evolve (ξ ω) p.1 p.2

omit m in
theorem initial_field_meas {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable[m₀] ξ) :
    Measurable[m₀.prod inferInstance] (Function.uncurry (initialField ξ)) := by
  let : MeasurableSpace Ω := m₀
  have h := Absorption.joint_heat
  unfold Absorption.Joint at h
  exact h.comp ((hξ.comp measurable_fst).prodMk measurable_snd)

theorem initial_field_finite {ξ : Ω → FiniteMeasure ℝ} (hξ : Measurable ξ)
    (hi : Integrable (fun ω => ((ξ ω).mass : ℝ)) P) : FiniteWeighted P 2 (initialField ξ) := by
  apply weighted_of_rep (restrictHeat.integrable_comp (init_integrable hξ hi))
  · exact ae_of_all _ fun ω => Absorption.Joint.sectionMeas Absorption.joint_heat (ξ ω)
  · exact ae_of_all _ fun ω => init_weighted (ξ ω)

variable [IsFiniteMeasure P]

theorem field_conditional (hv : FiniteWeighted P 2 V) (p : Tail.Pred F (readField V))
    (hh : FiniteWeighted P 2 H)
    (hm : Measurable (Function.uncurry H)) (h0 : ∀ z, Measurable[F 0] (fun ω => H ω z))
    (hs : Integrable S P) (he : ∀ᵐ ω ∂P, S ω =ᵐ[slab] weight • H ω)
    (hj : Integrable (M 1) P) (hu : Mild P S M V)
    (hc : P[S + M 1 | F 0] =ᵐ[P] S) (hs0 : Measurable[F 0] S) :
    ∀ᵐ z ∂rectangle, P[fun ω => V ω z | F 0] =ᵐ[P] fun ω => H ω z := by
  let R := fun q : Ω × ℝ × ℝ => readField V q.2.1.toNNReal q.1 q.2.2
  have hr : Measurable R := p.meas
  have hr' (ω : Ω) (z : ℝ × ℝ) (hz : z.1 ∈ Icc (0:ℝ) 1) : R (ω,z) = V ω z := by
    simp only [R,readField,Real.coe_toNNReal _ hz.1,Prod.mk.eta]
  have hr'' : R =ᵐ[P.prod rectangle] Function.uncurry V := by
    filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := P)).ae rectangle_ae]
      with q hq using hr' q.1 q.2 hq.1
  obtain ⟨hwv,hiv⟩ := rect_integrable hv (hr.aestronglyMeasurable.congr hr'')
  obtain ⟨hwh,hih⟩ := rect_integrable hh hm.aestronglyMeasurable
  let X := fun q : Ω × ℝ × ℝ => weight q.2 * (R q - H q.1 q.2)
  have hx : Measurable X := (measurable_weight.comp measurable_snd).mul (hr.sub hm)
  have hi : Integrable X (P.prod rectangle) := by
    apply (hwv.sub hwh).congr
    filter_upwards [hr''] with q hq
    simp only [X, hq, Function.uncurry, mul_sub, Pi.sub_apply]
  have hj0 : P[M 1 | F 0] =ᵐ[P] 0 := by
    have h := condExp_sub (hs.add hj) hs (F 0)
    rw [add_sub_cancel_left,condExp_of_stronglyMeasurable (F.le 0) hs0.stronglyMeasurable hs] at h
    filter_upwards [h,hc] with ω hw hw'
    rw [hw,Pi.sub_apply,hw',sub_self,Pi.zero_apply]
  have hjx : ∀ᵐ ω ∂P, M 1 ω =ᵐ[rectangle] fun z => X (ω,z) := by
    filter_upwards [hu,he] with ω hω hω'
    filter_upwards [ae_restrict_of_ae hω,ae_restrict_of_ae hω',
      ae_restrict_of_ae (Lp.coeFn_add (S ω) (M 1 ω)),rectangle_ae] with z h1 h2 h3 hz
    change (S ω + M 1 ω : Hilbert) z = weight z * V ω z at h1
    change S ω z = weight z * H ω z at h2
    rw [h3, Pi.add_apply,h2] at h1
    change M 1 ω z = weight z * (R (ω,z) - H ω z)
    rw [hr' ω z hz.1, mul_sub, ← h1, add_sub_cancel_left]
  have hh0 := section_conditional (F.le 0) measurable_strip hj hjx hx hi hj0
  filter_upwards [hh0,rectangle_ae,hiv.prod_left_ae,hih.prod_left_ae] with z hz hzt hvi hhi
  let v := fun ω => V ω z
  let w := fun ω => H ω z
  have heq : (fun ω => X (ω,z)) = weight z • (v - w) := by
    funext ω
    simp [X, hr' ω z hzt.1,v,w]
  rw [heq] at hz
  have hd := condExp_sub (show Integrable v P from hvi) (show Integrable w P from hhi) (F 0)
  rw [condExp_of_stronglyMeasurable (F.le 0) (h0 z).stronglyMeasurable hhi] at hd
  filter_upwards [hz,condExp_smul (μ := P) (weight z) (v - w) (F 0),hd] with ω h1 h2 h3
  rw [h2,Pi.smul_apply,h3,Pi.sub_apply,smul_eq_mul,Pi.zero_apply] at h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (weight_pos hzt.1.2 z.2).ne')

end Unified.Local20

#check Unified.Local20.field_conditional
#print axioms Unified.Local20.initial_field_meas
#print axioms Unified.Local20.initial_field_finite
#print axioms Unified.Local20.field_conditional
