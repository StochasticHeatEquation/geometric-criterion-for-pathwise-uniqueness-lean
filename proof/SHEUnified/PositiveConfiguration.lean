import SHEUnified.PositiveRecords
import SHEUnified.PoissonMeasureChain

open MeasureTheory ProbabilityTheory Set Unified.Theory14
open scoped ENNReal NNReal
namespace SHEUnified
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M] [StandardBorelSpace M]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {N : Ω → Measure (ℝ × M)} {v l : ℝ} {d : ℕ}

/-- Correlation for a construction measurable under the actual law
of the entire positive-time random measure. No prescription on finite
lists, path-space standardness, flow restart identity, or measurable
input cutoff is required. The law of the input is not replaced. -/
theorem positive_configuration_correlation (hv : 0 < v) (hl : 0 < l)
    (law : PoissonLaw P ((volume.restrict (Ioi (0 : ℝ))).prod η) N)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (V U : Measure (ℝ × M) → ℝ → State d)
    (hm : AEMeasurable (fun ν => V ν v) (P.map N))
    (he : ∀ᵐ ν ∂P.map N, Interlaces S f v Prod.fst F {p | ν {p} ≠ 0} (V ν) (U ν))
    (hf : ∀ᵐ ν ∂P.map N, (acceptedSet S v Prod.fst {p | ν {p} ≠ 0} (U ν)).Finite)
    (x y : State d) :
    0 ≤ covariance (fun ω => Real.exp (-l * ∑ i, (x i : ℝ) * (V (N ω) v i : ℝ)))
      (fun ω => Real.exp (-l * ∑ i, (y i : ℝ) * (V (N ω) v i : ℝ))) P := by
  obtain ⟨R,D,mr,md,recover⟩ := positive_poisson_record law
  letI : IsProbabilityMeasure (P.map R) :=
    ⟨by rw [Measure.map_apply mr MeasurableSet.univ,preimage_univ,measure_univ]⟩
  have dist : (P.map R).map D = P.map N :=
    (Measure.map_map md mr).trans (Measure.map_congr recover.symm)
  have sublaw := restrict_positive_poisson (poisson_law_of_decoder law mr md recover) v
  obtain ⟨I⟩ := timed_poisson_input sublaw
  let W := hm.mk (fun ν => V ν v)
  let X (z : ℕ → ChainCode) (t : ℝ) := if t = v then W (D z) else V (D z) t
  let T (z : ℕ → ChainCode) := U (D z)
  have mw : Measurable (fun z => X z v) := by
    simp only [X,ite_true]
    exact hm.measurable_mk.comp md
  have obs : ∀ᵐ ν ∂P.map N, V ν v = W ν := hm.ae_eq_mk
  have good : ∀ᵐ z ∂P.map R, Interlaces S f v Prod.fst F (massPoints D z) (X z) (T z) ∧
      (acceptedSet S v Prod.fst (massPoints D z) (T z)).Finite ∧ V (D z) v = X z v := by
    have all := he.and (hf.and obs)
    rw [← dist] at all
    filter_upwards [ae_of_ae_map md.aemeasurable all] with z h
    have hx : X z = V (D z) := by
      funext t
      by_cases ht : t = v
      · subst t
        simp only [X,ite_true]
        exact h.2.2.symm
      · exact if_neg ht
    rw [hx]
    exact ⟨h.1,h.2.1,rfl⟩
  refine recorded_poisson_correlation mr hv hl I S f F X T mw ?_ ?_
    (Y := fun ω => V (N ω) v) ?_ x y
  · filter_upwards [good] with z h using (restrict_mass_chain h.1).1
  · filter_upwards [good] with z h
    exact (restrict_mass_chain h.1).2.symm ▸ h.2.1
  · filter_upwards [recover,ae_of_ae_map mr.aemeasurable good] with ω h hp
    exact (congrArg (fun ν => V ν v) h).trans hp.2.2

/-- Observation-law formulation for a chain given on the original
space and driven by the *full* positive-time random measure. The
canonical construction sees its restriction, never a fresh draw.
Equality of terminal values follows from common input and simplicity. -/
theorem positive_observation_identification (hv : 0 < v) (hl : 0 < l)
    (law : PoissonLaw P ((volume.restrict (Ioi (0 : ℝ))).prod η) N)
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)
    (V U : Measure (ℝ × M) → ℝ → State d)
    (hm : AEMeasurable (fun ν => V ν v)
      (P.map (fun ω => (N ω).restrict (Ioc 0 v ×ˢ univ))))
    (he : ∀ᵐ ν ∂P.map (fun ω => (N ω).restrict (Ioc 0 v ×ˢ univ)),
      Interlaces S f v Prod.fst F {p | ν {p} ≠ 0} (V ν) (U ν))
    (hf : ∀ᵐ ν ∂P.map (fun ω => (N ω).restrict (Ioc 0 v ×ˢ univ)),
      (acceptedSet S v Prod.fst {p | ν {p} ≠ 0} (U ν)).Finite)
    (X T : Ω → ℝ → State d)
    (hx : ∀ᵐ ω ∂P, Interlaces S f v Prod.fst F (massPoints N ω) (X ω) (T ω))
    (ht : ∀ᵐ ω ∂P, (acceptedSet S v Prod.fst (massPoints N ω) (T ω)).Finite)
    (x y : State d) :
    (∀ᵐ ω ∂P, X ω v = V ((N ω).restrict (Ioc 0 v ×ˢ univ)) v) ∧
    0 ≤ covariance (fun ω => test l x (X ω v)) (fun ω => test l y (X ω v)) P := by
  refine identify_constructed_chain hv hl (restrict_positive_poisson law v)
    S f F V U hm he hf X T ?_ ?_ x y
  · filter_upwards [hx] with ω h using (restrict_mass_chain h).1
  · filter_upwards [hx,ht] with ω h fin using (restrict_mass_chain h).2.symm ▸ fin

/-- Full-law formulation with a separate version on the original
space. Both paths use the very same N. Their agreement at v is an
output, not an identification or a distributional assumption. -/
theorem positive_configuration_identification (hv : 0 < v) (hl : 0 < l)
    (law : PoissonLaw P ((volume.restrict (Ioi (0 : ℝ))).prod η) N)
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
    0 ≤ covariance (fun ω => Real.exp (-l * ∑ i, (x i : ℝ) * (X ω v i : ℝ)))
      (fun ω => Real.exp (-l * ∑ i, (y i : ℝ) * (X ω v i : ℝ))) P := by
  obtain ⟨R,D,mr,md,eq⟩ := positive_poisson_record law
  have mN : AEMeasurable N P := (md.comp mr).aemeasurable.congr eq.symm
  obtain ⟨I⟩ := timed_poisson_input (restrict_positive_poisson law v)
  have agree : ∀ᵐ ω ∂P, X ω v = V (N ω) v := by
    filter_upwards [hx,ht,poisson_time_simple I,ae_of_ae_map mN he,ae_of_ae_map mN hf]
      with ω hX hT hs hV hU
    obtain ⟨a,b⟩ := restrict_mass_chain hX
    have hv' : Interlaces S f v Prod.fst F (massPoints N ω) (V (N ω)) (U (N ω)) := hV
    obtain ⟨c,e⟩ := restrict_mass_chain hv'
    exact common_path_terminal hv hs (a.path (b.symm ▸ hT)) (c.path (e.symm ▸ hU))
  have result : 0 ≤ covariance (fun ω => test l x (V (N ω) v)) (fun ω => test l y (V (N ω) v)) P :=
    positive_configuration_correlation hv hl law S f F V U hm he hf x y
  refine ⟨agree,?_⟩
  change 0 ≤ covariance (fun ω => test l x (X ω v)) (fun ω => test l y (X ω v)) P
  have mean (z : State d) :
      (∫ ω, test l z (X ω v) ∂P) = ∫ ω, test l z (V (N ω) v) ∂P :=
    integral_congr_ae (agree.mono fun _ e => congrArg (test l z) e)
  unfold covariance at result ⊢
  rw [mean x,mean y]
  refine result.trans_eq (integral_congr_ae ?_)
  filter_upwards [agree] with ω e
  rw [e]

end SHEUnified
