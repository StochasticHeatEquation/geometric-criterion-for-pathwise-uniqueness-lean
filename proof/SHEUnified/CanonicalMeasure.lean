import SHEUnified.MeasureRecovery
import SHEUnified.FullRecordLaw

open MeasureTheory ProbabilityTheory Set Unified.Theory14
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified
variable {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {d : ℕ} {v l : ℝ} {N : Ω → Measure (ℝ × M)}

/-- Recover the measure itself from the disjoint slices of one record. -/
def decodeMeasure (η : Measure M) [SigmaFinite η] (z : ChainCode) : Measure (ℝ × M) :=
  Measure.count.restrict (recordPoints η z)

theorem decodeMeasure_measurable (η : Measure M) [SigmaFinite η] :
    Measurable (decodeMeasure η) := by
  apply Measure.measurable_of_measurable_coe
  intro B mb
  simp only [decodeMeasure,Measure.restrict_apply mb,recordMass_exact]
  exact recordMass_measurable η mb

theorem decodeMeasure_support (η : Measure M) [SigmaFinite η] (z : ChainCode) :
    {p | decodeMeasure η z {p} ≠ 0} = recordPoints η z := by
  ext p
  simp only [mem_setOf_eq,decodeMeasure,Measure.restrict_apply (measurableSet_singleton _)]
  by_cases hp : p ∈ recordPoints η z
  · rw [singleton_inter_of_mem hp,Measure.count_singleton]
    exact iff_of_true one_ne_zero hp
  · rw [singleton_inter_of_notMem hp,measure_empty]
    exact iff_of_false (not_not.mpr rfl) hp

/-- Identity of the actual input law, not just a collection of
one-dimensional count distributions. This construction only uses the
random measure and its Poisson law, before a chain is specified. -/
theorem recover_poisson_law (law : PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η) N)
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) (massPoints N)) :
    (N =ᵐ[P] decodeMeasure η ∘ chainRecord I) ∧
    (P.map (chainRecord I)).map (decodeMeasure η) = P.map N := by
  have eq : N =ᵐ[P] decodeMeasure η ∘ chainRecord I := by
    filter_upwards [poisson_measure_is_counting law,recordPoints_exact I] with ω h hr
    change N ω = Measure.count.restrict (recordPoints η (chainRecord I ω))
    rw [hr]
    exact h
  refine ⟨eq,?_⟩
  rw [Measure.map_map (decodeMeasure_measurable η) (chainRecord_exact I).1]
  exact Measure.map_congr eq.symm

/-- Configuration-law form. The construction is only required under
the given Poisson measure's own distribution. In particular it need
not work, or be measurable, on finite truncations of a typical input.
The terminal version may be measurable only after completion. -/
theorem poisson_configuration_correlation (hv : 0 < v) (hl : 0 < l)
    (law : PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η) N)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (V U : Measure (ℝ × M) → ℝ → State d)
    (hm : AEMeasurable (fun ν => V ν v) (P.map N))
    (he : ∀ᵐ ν ∂P.map N, Interlaces S f v Prod.fst F {p | ν {p} ≠ 0} (V ν) (U ν))
    (hf : ∀ᵐ ν ∂P.map N, (acceptedSet S v Prod.fst {p | ν {p} ≠ 0} (U ν)).Finite)
    (x y : State d) :
    0 ≤ covariance (fun ω => test l x (V (N ω) v)) (fun ω => test l y (V (N ω) v)) P := by
  obtain ⟨I⟩ := timed_poisson_input law
  obtain ⟨J⟩ := chainRecord_input I
  obtain ⟨recover,dist⟩ := recover_poisson_law law I
  have mr := (chainRecord_exact I).1
  have md := decodeMeasure_measurable η
  let Q := P.map (chainRecord I)
  let W := hm.mk (fun ν => V ν v)
  let X (z : ChainCode) (t : ℝ) :=
    if t = v then W (decodeMeasure η z) else V (decodeMeasure η z) t
  let T (z : ChainCode) := U (decodeMeasure η z)
  have mw : Measurable (fun z => X z v) := by
    simp only [X,ite_true]
    exact hm.measurable_mk.comp md
  have obs : ∀ᵐ ν ∂P.map N, V ν v = W ν := hm.ae_eq_mk
  have hold : ∀ᵐ z ∂Q, Interlaces S f v Prod.fst F (recordPoints η z) (X z) (T z) ∧
      (acceptedSet S v Prod.fst (recordPoints η z) (T z)).Finite ∧
      V (decodeMeasure η z) v = X z v := by
    have all := he.and (hf.and obs)
    rw [← dist] at all
    filter_upwards [ae_of_ae_map md.aemeasurable all] with z h
    obtain ⟨hz,fin,eq⟩ := h
    have hx : X z = V (decodeMeasure η z) := by
      funext t
      by_cases ht : t = v
      · subst t
        simp only [X,ite_true]
        exact eq.symm
      · exact if_neg ht
    rw [decodeMeasure_support] at hz fin
    rw [hx]
    exact ⟨hz,fin,rfl⟩
  refine recorded_poisson_correlation mr hv hl J S f F X T mw
    (hold.mono fun _ h => h.1) (hold.mono fun _ h => h.2.1) ?_ x y
  filter_upwards [recover,ae_of_ae_map mr.aemeasurable hold] with ω h heq
  exact (congrArg (fun ν => V ν v) h).trans heq.2.2

/-- The evaluation on the Poisson configuration law also covers a
separately specified version of the actual process. No equality of
terminal states or of the two process laws is supplied as an input. -/
theorem identify_constructed_chain (hv : 0 < v) (hl : 0 < l)
    (law : PoissonLaw P ((volume.restrict (Ioc 0 v)).prod η) N)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (V U : Measure (ℝ × M) → ℝ → State d)
    (hm : AEMeasurable (fun ν => V ν v) (P.map N))
    (he : ∀ᵐ ν ∂P.map N, Interlaces S f v Prod.fst F {p | ν {p} ≠ 0} (V ν) (U ν))
    (hf : ∀ᵐ ν ∂P.map N, (acceptedSet S v Prod.fst {p | ν {p} ≠ 0} (U ν)).Finite)
    (X T : Ω → ℝ → State d)
    (hx : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (massPoints N ω) (X ω) (T ω))
    (ht : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (massPoints N ω) (T ω)).Finite)
    (x y : State d) :
    (∀ᵐ ω ∂P, X ω v = V (N ω) v) ∧
    0 ≤ covariance (fun ω => test l x (X ω v)) (fun ω => test l y (X ω v)) P := by
  obtain ⟨I⟩ := timed_poisson_input law
  have mN : AEMeasurable N P :=
    ((decodeMeasure_measurable η).comp (chainRecord_exact I).1).aemeasurable.congr
      (recover_poisson_law law I).1.symm
  have eq : ∀ᵐ ω ∂P, X ω v = V (N ω) v := by
    filter_upwards [hx,ht,poisson_time_simple I,ae_of_ae_map mN he,ae_of_ae_map mN hf]
      with ω hX hT hs hV hU
    exact common_path_terminal hv hs (hX.path hT) (hV.path hU)
  have result := poisson_configuration_correlation hv hl law S f F V U hm he hf x y
  refine ⟨eq,?_⟩
  have mean (z : State d) :
      (∫ ω, test l z (X ω v) ∂P) = ∫ ω, test l z (V (N ω) v) ∂P :=
    integral_congr_ae (eq.mono fun _ e => congrArg (test l z) e)
  unfold covariance at result ⊢
  rw [mean x,mean y]
  refine result.trans_eq (integral_congr_ae ?_)
  filter_upwards [eq] with ω e
  rw [e]

end SHEUnified
