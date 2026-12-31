import Unified.ResolveWalsh
import Unified.ResolvePoissonTilt
import Unified.RenewWalshTerminal
import Unified.RenewJumpOperator
import Unified.Local16.RegBoundsTrue

open MeasureTheory ProbabilityTheory SheTheorem Unified Unified.Shift Unified.Resolve
open Set Filter Topology TopologicalSpace
open scoped NNReal ENNReal BoundedContinuousFunction

noncomputable section
namespace SHEUnified.Group19
universe v
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {X : Paths.Process Ω} {μ : FM} {u z : Paths.Field Ω}

open Unified.Gaussian Unified.Mild
variable {W : WhiteNoise P F}

/-- The test field is the given amplitude with exponent one. The density of X is z. -/
def WhiteEquationAt (W : WhiteNoise P F) (μ : FM) (X : Paths.Process Ω)
    (u : Paths.Field Ω) (hu : Paths.PredictableField F.predictable u) : Prop :=
  ∀ f, ∀ hf : IsTest f, WeakIdentity W 1 μ X u hu f hf

-- Adapted from the fixed-baseline operator proof, using a predictable amplitude.
theorem linear_white_operator (w : WhiteInput W 1 u)
    (eq : WhiteEquationAt W μ X u w.predictable)
    (T : ℝ≥0) :
    ∃ J, Operator P X T J ∧ ∀ f, Good f →
      ∃ (hH : PredictableField F (integrand 1 u f))
        (hL : LocallySquareIntegrable P (integrand 1 u f)),
        J f =ᵐ[P] fun ω => Real.sqrt 2 * localIntegral W hH hL T ω := by
  have hpredict := w.predictable
  refine ⟨w.noise T, ⟨w.noise_zero T,fun hf hg => w.noise_add hf hg T,
    fun hf hb hg hl => w.noise_limit hf hb hg hl T,?_⟩,?_⟩
  · intro s t hs ht φ hf
    obtain ⟨_,hL,he⟩ := eq φ hf
    obtain ⟨B,hB⟩ := hf.2.exists_bound_of_continuous hf.1.continuous
    have hp : Good (fun z => φ z.2) :=
      ⟨hf.1.continuous.measurable.comp measurable_snd,B,fun z => hB _⟩
    filter_upwards [he,w.noise_block hs ht hf] with ω hw hn
    obtain ⟨_,_,ha,ea⟩ := hw s
    obtain ⟨_,_,hb,eb⟩ := hw t
    have hsub := hb.mono_set (Ioc_subset_Ioc_left (show 0 ≤ (s : ℝ) from s.val_nonneg))
    refine ⟨hsub, ?_⟩
    have hu : Ioc (0:ℝ) s ∪ Ioc (s:ℝ) t = Ioc 0 (t:ℝ) := Ioc_union_Ioc_eq_Ioc s.val_nonneg (NNReal.coe_le_coe.mpr hs)
    have hi := setIntegral_union (s := Ioc (0 : ℝ) s) (t := Ioc (s : ℝ) t)
      (disjoint_left.mpr (fun _ hx hy => not_lt_of_ge hx.2 hy.1))
      measurableSet_Ioc ha hsub
    rw [hu] at hi
    rw [eb, ea, hi, hn, Pi.sub_apply]
    simp only [WhiteInput.noise,dite_eq_left hp]
    ring
  · intro f hf
    refine ⟨predictable_integrand hpredict 1 hf.1,w.testLocal hf,ae_of_all _ fun ω => ?_⟩
    simp only [WhiteInput.noise,dite_eq_left hf]


theorem linear_white_terminal (path : RandomPaths P F 2 (fun _ => μ) X z)
    (w : WhiteInput W 1 u) (eq : WhiteEquationAt W μ X u w.predictable)
    (T : ℝ≥0) (f : ℝ →ᵇ ℝ) (hf : Integrable f) :
    ∃ (hH : PredictableField F (integrand 1 u (backward T T f)))
      (hL : LocallySquareIntegrable P (integrand 1 u (backward T T f))),
      ∀ᵐ ω ∂P, pair (X T ω) f = pair μ (heat f T) + Real.sqrt 2 * localIntegral W hH hL T ω := by
  obtain ⟨J,op,hJ⟩ := linear_white_operator w eq T
  obtain ⟨hh,hl,hj⟩ := hJ (backward T T f) (backward_good T T f)
  refine ⟨hh,hl,?_⟩
  filter_upwards [random_terminal op path f hf,hj] with ω hw e
  rw [← e]
  exact hw

omit [IsProbabilityMeasure P] [F.IsRightContinuous] [F.IsComplete P] in
theorem linear_energy {H : ℝ≥0 → Ω → ℝ → ℝ} (hh : PredictableField F H) (ω : Ω)
    (t : ℝ≥0) (hw : pathEnergy H t ω ≠ ∞) : (pathEnergy H t ω).toReal =
      ∫ s in Ioc (0:ℝ) (t:ℝ), ∫ x, H s.toNNReal ω x ^ 2 := by
  have hm : Measurable (fun p : (ℝ≥0 × Ω) × ℝ => H p.1.1 p.1.2 p.2) :=
    Measurable.mono hh
      (MeasurableSpace.prod_mono (predictable_le_ambient F) le_rfl) le_rfl
  have hf : Measurable (fun p : ℝ × ℝ => H p.1.toNNReal ω p.2 ^ 2) :=
    (hm.comp (((measurable_fst.real_toNNReal).prodMk measurable_const).prodMk measurable_snd)).pow_const _
  have he : Measurable (spatialEnergy H ω) := hf.eNorm.lintegral_prod_right'
  change (pathEnergy H t ω).toReal = _
  rw [pathEnergy,← integral_toReal he.aemeasurable (ae_lt_top he hw)]
  apply integral_congr_ae
  filter_upwards with s
  have hm' : Measurable (fun x => H s.toNNReal ω x ^ 2) :=
    hf.comp (measurable_const.prodMk measurable_id)
  rw [spatialEnergy, show (∫⁻ x, ‖H s.toNNReal ω x ^ 2‖ₑ).toReal =
      ∫ x, H s.toNNReal ω x ^ 2 by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _)
        hm'.aestronglyMeasurable]
      simp only [Real.eNorm_of_nonneg (sq_nonneg _)]]


theorem linear_charge (w : WhiteInput W 1 u) (f : Probe) (r : ℝ) (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (pathEnergy (integrand 1 u (fun p => (f.flow (r-p.1)).f p.2)) t ω).toReal =
      charge u 2 2 f r t ω := by
  filter_upwards [w.testLocal (f.flow_good r) t] with ω hw
  rw [linear_energy (predictable_integrand w.predictable 1 (f.flow_good r).1) ω t hw]
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with x
  simp only [integrand,Real.rpow_one,mul_pow,Real.rpow_two]

theorem linear_white_tilt (path : RandomPaths P F 2 (fun _ => μ) X z)
    (w : WhiteInput W 1 u) (eqn : WhiteEquationAt W μ X u w.predictable) :
    TiltEquation P F X u 2 2 := by
  intro f r s t hst ht A hA
  let D := fun _ω : Ω => pair μ (f.flow r).f
  let H := integrand 1 u (fun p => (f.flow (r-p.1)).f p.2)
  have hd : Measurable[F 0] D := measurable_const
  have hp : PredictableField F H := predictable_integrand w.predictable 1 (f.flow_good r).1
  have hl : LocallySquareIntegrable P H := w.testLocal (f.flow_good r)
  have he (v : ℝ≥0) (hv : v ≤ t) : ∀ᵐ ω ∂P,
      pair (X v ω) (f.flow (r-v)).f = D ω + Real.sqrt 2 * localIntegral W hp hl v ω := by
    have hvr := (NNReal.coe_le_coe.mpr hv).trans_lt ht
    obtain ⟨hj,hjl,hw⟩ := linear_white_terminal path w eqn v (f.flow (r-v)).f (f.flow (r-v)).int
    have eq : integrand 1 u (Mild.backward v v (f.flow (r-v)).f) =
        stopField (fun _ => (v:WithTop ℝ≥0)) H := by
      rw [f.flow_backward hvr]
      funext z ω y
      simp only [integrand,Mild.onTime,stopField,H,WithTop.coe_le_coe,indicator,mem_Ioc]
      split_ifs <;> simp
    filter_upwards [hw,walsh_match W hp hl v hj hjl eq] with ω hw' hw''
    rw [hw',f.flow_heat hvr,hw'']
  have hb := walsh_bound W hp hl (D:=D) (T:=t) fun v hv =>
    (he v hv).mono fun ω hω => ((f.flow (r-v)).pair_nonneg (X v ω)).trans_eq hω
  have hy (v : ℝ≥0) (hv : v ≤ t) :
      tilt X u 2 2 f r v =ᵐ[P] walshValue W hp hl D v := by
    filter_upwards [he v hv,linear_charge w f r v] with ω hw hc
    rw [tilt,Probe.test,← Real.exp_add,hw,← hc,walshValue,WalshExp.logValue]
    congr 1
    ring
  exact (integral_congr_ae (ae_restrict_of_ae (hy t le_rfl))).trans
    ((walsh_mart W hp hl hd hb hst le_rfl hA).trans
      (integral_congr_ae (ae_restrict_of_ae (hy s hst))).symm)


end SHEUnified.Group19
end

#check @SHEUnified.Group19.WhiteEquationAt
#print axioms SHEUnified.Group19.WhiteEquationAt
#check @SHEUnified.Group19.linear_white_operator
#print axioms SHEUnified.Group19.linear_white_operator
#check @SHEUnified.Group19.linear_white_terminal
#print axioms SHEUnified.Group19.linear_white_terminal
#check @SHEUnified.Group19.linear_energy
#print axioms SHEUnified.Group19.linear_energy
#check @SHEUnified.Group19.linear_charge
#print axioms SHEUnified.Group19.linear_charge
#check @SHEUnified.Group19.linear_white_tilt
#print axioms SHEUnified.Group19.linear_white_tilt
