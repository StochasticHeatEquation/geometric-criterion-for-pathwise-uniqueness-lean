import Unified.Local18.FlowWindow

/-! Remove the charge on an event in the past. Before the cut the
two auxiliary integrals agree by conditioning at the cut. After it
we condition at each deterministic integration time. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open Unified.Shift Unified.Shift.Endpoint Unified.HeatStart Unified.Resolve
open scoped NNReal ENNReal BoundedContinuousFunction

namespace Unified.Local18
local notation "FM" => FiniteMeasure ℝ
universe v

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {u : Paths.Field Ω}

open Unified.Resolve.Untilt
variable {a j r : ℝ} {s t : ℝ≥0} {f : Probe} {ξ : Ω → FM} {B : Set Ω}

theorem tilt_past_mul (he : TiltEquation P F X u a j) (h : RandomPaths P F a ξ X u)
    (hst : s ≤ t) (ht : (t:ℝ) < r) (hb : MeasurableSet[F s] B)
    {w : Ω → ℝ} (mw : Measurable[F s] w) (hi : Integrable (w * tilt X u a j f r t) P) :
    (∫ ω in B, w ω * tilt X u a j f r t ω ∂P) =
      ∫ ω in B, w ω * tilt X u a j f r s ω ∂P := by
  have hc : P[tilt X u a j f r t | F s] =ᵐ[P] tilt X u a j f r s :=
    (ae_eq_condExp_of_forall_setIntegral_eq (F.le s) (tilt_int h j f r t)
      (fun _ _ _ => (tilt_int h j f r s).integrableOn)
      (fun A hA _ => (he f r s t hst ht A hA).symm)
      (tilt_adapted h j f r s).aestronglyMeasurable).symm
  have hd := condExp_mul_of_stronglyMeasurable_left mw.stronglyMeasurable hi (tilt_int h j f r t)
  change (∫ ω in B, (w * tilt X u a j f r t) ω ∂P) = _
  rw [← setIntegral_condExp (F.le s) hi hb]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae hd,ae_restrict_of_ae hc] with ω eq eq'
  rw [eq,Pi.mul_apply,eq']

def auxRead (P : Measure Ω) (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a j : ℝ) (f : Probe) (r : ℝ) (t : ℝ≥0) (B : Set Ω) (v : ℝ) :=
  ∫ ω in B, aux X u a j f r t v ω ∂P

theorem aux_read (h : RandomPaths P F a ξ X u) (hi : PriceInt P u a j f r t) (B : Set Ω) :
    IntegrableOn (auxRead P X u a j f r t B) (Ioc 0 (t:ℝ)) ∧
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, tilt X u a j f r t ω ∂P) +
        ∫ v in Ioc 0 (t:ℝ), auxRead P X u a j f r t B v := by
  have ha := (aux_int h hi).mono_measure (Measure.prod_mono le_rfl
    (show P.restrict B ≤ P from Measure.restrict_le_self))
  have e : (fun ω => (f.flow (r-t)).test (X t ω)) =ᵐ[P.restrict B]
      fun ω => tilt X u a j f r t ω + ∫ v in Ioc 0 (t:ℝ), aux X u a j f r t v ω := by
    filter_upwards [ae_restrict_of_ae hi.prod_left_ae] with ω hw
    exact aux_primitive X hw
  refine ⟨ha.integral_prod_left,?_⟩
  unfold auxRead
  rw [integral_congr_ae e,integral_integral_swap ha]
  exact integral_add (tilt_int h j f r t).integrableOn ha.integral_prod_right

def obsRate (X : Paths.Process Ω) (u : Paths.Field Ω)
    (a j : ℝ) (f : Probe) (r : ℝ) (v : ℝ) (ω : Ω) :=
  (f.flow (r-v)).test (X v.toNNReal ω) * price u a j f r v.toNNReal ω

theorem event_balance (he : TiltEquation P F X u a j) (h : RandomPaths P F a ξ X u)
    (hi : PriceInt P u a j f r t) (hst : s ≤ t) (ht : (t:ℝ) < r)
    (hb : MeasurableSet[F s] B) :
    (∫ ω in B, (f.flow (r-t)).test (X t ω) ∂P) =
      (∫ ω in B, (f.flow (r-s)).test (X s ω) ∂P) +
      ∫ v in Ioc (s:ℝ) (t:ℝ), ∫ ω in B, obsRate X u a j f r v ω ∂P := by
  have hs : Ioc (0:ℝ) (s:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_right (NNReal.coe_le_coe.mpr hst)
  have hi' : PriceInt P u a j f r s :=
    hi.mono_measure (Measure.prod_mono (Measure.restrict_mono hs le_rfl) le_rfl)
  obtain ⟨ia,ea⟩ := aux_read h hi B
  obtain ⟨_,eb⟩ := aux_read h hi' B
  have hi₀ := (aux_int h hi).prod_right_ae
  have mf (v : ℝ) : Measurable[F v.toNNReal] (factor u a j f r v.toNNReal) :=
    (charge_adapted h.predictable a j f r _).exp.mul (price_adapted h.predictable a j f r _)
  have eq₁ : (∫ v in Ioc 0 (s:ℝ), auxRead P X u a j f r t B v) =
      ∫ v in Ioc 0 (s:ℝ), auxRead P X u a j f r s B v := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono hs le_rfl) hi₀,
      ae_restrict_mem measurableSet_Ioc] with v hv hvs
    exact tilt_past_mul he h hst ht hb ((mf v).mono
      (F.mono (Real.toNNReal_le_iff_le_coe.mpr hvs.2)) le_rfl) hv
  have hd : Ioc (0:ℝ) (t:ℝ) \ Ioc 0 (s:ℝ) = Ioc (s:ℝ) (t:ℝ) := by
    ext v
    simp only [mem_Ioc,Set.mem_sdiff]
    have := s.coe_nonneg
    grind
  have sub : Ioc (s:ℝ) (t:ℝ) ⊆ Ioc 0 (t:ℝ) := Ioc_subset_Ioc_left s.coe_nonneg
  have eq₂ : (∫ v in Ioc (s:ℝ) (t:ℝ), auxRead P X u a j f r t B v) =
      ∫ v in Ioc (s:ℝ) (t:ℝ), ∫ ω in B, obsRate X u a j f r v ω ∂P := by
    apply integral_congr_ae
    filter_upwards [ae_mono (Measure.restrict_mono sub le_rfl) hi₀,
      ae_restrict_mem measurableSet_Ioc] with v hv hvs
    have vs : s ≤ v.toNNReal := by
      rw [← NNReal.coe_le_coe,Real.coe_toNNReal _ (sub hvs).1.le]
      exact hvs.1.le
    have vt := Real.toNNReal_le_iff_le_coe.mpr hvs.2
    refine (tilt_past_mul he h vt ht (F.mono vs _ hb) (mf v) hv).trans ?_
    apply integral_congr_ae
    filter_upwards with ω
    simp only [Untilt.factor,tilt,obsRate,Real.coe_toNNReal _ (sub hvs).1.le,Real.exp_neg]
    field_simp
  have ed := setIntegral_sdiff measurableSet_Ioc ia hs
  rw [hd,eq₁,eq₂] at ed
  rw [ea,eb,he f r s t hst ht B hb,ed]
  ring

end Unified.Local18
