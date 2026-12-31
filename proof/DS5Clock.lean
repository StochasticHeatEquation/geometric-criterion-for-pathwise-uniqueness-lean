import DS5Left

/-! Closure of the measure identity in the original joint space-time law,
    including jumps. Only the deterministic-start backward clock remains. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified DS5.Box DS5.Moments DS5.Freeze
open scoped NNReal ENNReal
namespace DS5.Peak
set_option maxHeartbeats 480000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} {Y : Paths.Process Ω} {μ : FiniteMeasure ℝ} {u V : Paths.Field Ω}
  {Ξ : Type*} [MeasurableSpace Ξ] {γ q K L : ℝ}

theorem ae_left (hl : Paths.RepresentsLeft P Y u) :
    ∀ᵐ t ∂tv, ∀ᵐ ω ∂P, (left Y t ω : Measure ℝ) = Paths.densityMeasure (u t ω) := by
  have k := Measure.ae_ae_of_ae_prod (Measure.measurePreserving_swap.quasiMeasurePreserving.ae hl)
  have a := time_ae (p:=fun s => ∀ᵐ ω ∂P,
    (left Y s.toNNReal ω : Measure ℝ) = Paths.densityMeasure (u s.toNNReal ω)) k
  simpa only [Real.toNNReal_coe] using a

theorem left_identification (hl : Paths.RepresentsLeft P Y u)
    (hu : Paths.PredictableField F.predictable u) (hv : Measurable (fld V))
    (density : ∀ t ∈ timeBox, ∀ᵐ ω ∂P, (left Y t ω : Measure ℝ) = Paths.densityMeasure (V t ω)) :
    ∀ᵐ p ∂area, ∀ᵐ ω ∂P, fld V (ω,p) = fld u (ω,p) := by
  have h1 := field_meas hu
  have h : ∀ᵐ r ∂tv.prod (P.prod xv),
      fld V (r.2.1,r.1,r.2.2) = fld u (r.2.1,r.1,r.2.2) := by
    have m1 : Measurable (fun r : ℝ≥0 × Ω × ℝ => (r.2.1,r.1,r.2.2)) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hv.comp m1) (h1.comp m1))).mpr ?_
    have ht : MeasurableSet timeBox := measurable_coe_nnreal_real measurableSet_Icc
    filter_upwards [ae_left hl,ae_restrict_mem ht] with t k ht'
    have m2 : Measurable (fun r : Ω × ℝ => (r.1,t,r.2)) := by fun_prop
    refine (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun (hv.comp m2) (h1.comp m2))).mpr ?_
    filter_upwards [k,density t ht'] with ω hω hω'
    have eq := (withDensity_eq_iff_of_sigmaFinite (in_slice hv t ω).aemeasurable (in_slice h1 t ω).aemeasurable).mp
      (hω'.symm.trans hω)
    apply ae_restrict_of_ae
    filter_upwards [eq] with x hx
    exact congrArg NNReal.toReal (ENNReal.coe_injective hx)
  have mp := ((MeasurePreserving.id tv).prod
    (Measure.measurePreserving_swap (μ:=xv) (ν:=P))).comp
    (measurePreserving_prodAssoc tv xv P)
  exact Measure.ae_ae_of_ae_prod (mp.quasiMeasurePreserving.ae h)


theorem peaks_to_poles (ma : Adapted F Y)
    (hc : ∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) (hl : Paths.RepresentsLeft P Y u)
    (hu : Paths.PredictableField F.predictable u)
    (h : Maximal P F μ Y γ q K) (hq : 1 ≤ q) (hk : 0 ≤ K) :
    PoleReads P F (fun _ => μ) u γ q K := by
  obtain ⟨X,hm,hd,he⟩ := SHEClosed.Conditional.cadlag_version P Y (fun _ => ma.measurable) hc
  have a := left_identification hl hu (terminal_meas hm hd)
    (fun _ ht => density ma hc hm hd he h hq hk ht)
  have b := reads_of_clock he (clock h)
  filter_upwards [Mass.inside,a] with p hp hw
  obtain ⟨H,Z,hm,h0,h1,hb⟩ := b p.1 hp.1 p.2 hp.2
  exact ⟨H,Z,hm,h0,h1.trans hw,hb⟩

def Ordinary (P : Measure Ω) (F : Filtration ℝ≥0 m) (Z : Ω → Ξ)
    (V : Paths.Field (FiniteMeasure ℝ × Ξ)) (L γ q K : ℝ) : Prop :=
  ∀ x ∈ Local18.box L, ∃ Y : Paths.Process Ω,
    let u := rule V (fun _ => x) Z
    Adapted F Y ∧ (∀ᵐ ω ∂P, IsCadlag (fun s => Y s ω)) ∧ Paths.RepresentsLeft P Y u ∧
    Paths.PredictableField F.predictable u ∧ Maximal P F x Y γ q K

theorem from_clock (hL : 0 < L) (hg : 0 < γ) (hq : 1 < q) (hk : 0 ≤ K) :
    ∃ d H : ℝ, 0 < d ∧ 0 ≤ H ∧
      ∀ (Z : Ω → Ξ) (V : Paths.Field (FiniteMeasure ℝ × Ξ)) (g : Ω → FiniteMeasure ℝ),
        Measurable Z → Indep (F 0) (MeasurableSpace.comap Z inferInstance) P →
        Measurable (fld V) → Measurable[F 0] g → (∀ᵐ ω ∂P, g ω ∈ Local18.box L) →
        Ordinary P F Z V L γ q K → FieldBounds P F (rule V g Z) q d H := by
  obtain ⟨d,H,hd,hh,h⟩ := uniform_fields (P:=P) (F:=F) hL hg (zero_lt_one.trans hq) hk
  refine ⟨d,H,hd,hh,?_⟩
  intro Z V g mz hi mv mg hb he
  refine conditional_field mg mz hi mv hq ?_
  filter_upwards [hb] with ω hw
  obtain ⟨Y,ma,hc,hl,hu,hk'⟩ := he (g ω) hw
  exact h (fun _ => g ω) _ (ae_of_all _ fun _ => hw) hu (peaks_to_poles ma hc hl hu hk' hq.le hk)


#print axioms ae_left
#print axioms left_identification
#print axioms peaks_to_poles
#print axioms from_clock
end DS5.Peak
