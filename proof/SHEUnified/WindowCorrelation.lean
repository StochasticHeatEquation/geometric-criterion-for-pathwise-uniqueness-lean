import SHEUnified.RecordedCorrelation
import SHEUnified.FiniteReplay
import SHEUnified.WindowLaw

open MeasureTheory ProbabilityTheory Set Unified.Theory14
open scoped ENNReal NNReal
noncomputable section
namespace SHEUnified

variable {M Ω : Type} [MeasurableSpace M] [StandardBorelSpace M] [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {η : Measure M} [SigmaFinite η]
    {d : ℕ} {v l : ℝ} {A : Ω → Set (ℝ × M)}
    (S : Scheme d (ℝ × M)) (f : State d) (F : ℝ → ℝ → State d →o State d)

open Classical in
/-- The finite deterministic calculation only matters on strictly ordered
timed lists in (0,v]. On invalid lists its extension has a constant value. -/
def finiteTerminal (v : ℝ) (w : List (ℝ × M)) : State d :=
  if timeOrdered w ∧ ∀ p ∈ w, p.1 ∈ Ioc 0 v then observe S f F w v else f

/-- The only measurability used for the interlacing algorithm. No
description of its action on an arbitrary infinite configuration is required. -/
def MeasurableConstruction (v : ℝ) : Prop :=
  ∀ n : ℕ, Measurable fun u : Fin n → ℝ × M => finiteTerminal S f F v (List.ofFn u)

theorem record_times (J : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A) :
    ∀ᵐ ω ∂P, ∀ p ∈ A ω, p.1 ∈ Ioc 0 v := by
  let B : Set (ℝ × M) := (Ioc 0 v)ᶜ ×ˢ univ
  have mb : MeasurableSet B := measurableSet_Ioc.compl.prod MeasurableSet.univ
  have null : ((volume.restrict (Ioc 0 v)).prod η) B = 0 := by
    unfold B
    rw [Measure.prod_prod,Measure.restrict_apply measurableSet_Ioc.compl]
    simp
  filter_upwards [J.avoid mb null] with ω h
  intro p hp
  by_contra hn
  exact h hp ⟨hn,mem_univ _⟩

/-- On the record space the actual replay satisfies the local
identities, including the pre-state rule. Its terminal value is replaced
by the finite Borel computation on the null set of invalid time lists. -/
theorem replay_on_records (flow : FlowOn v F) (hv : 0 < v)
    (hcalc : MeasurableConstruction S f F v)
    {Q : Measure WindowCode} [IsProbabilityMeasure Q]
    (J : Dual.Input Q ((volume.restrict (Ioc 0 v)).prod η) (windowPoints M)) :
    ∃ V U : WindowCode → ℝ → State d, Measurable (fun z => V z v) ∧
      ∀ᵐ z ∂Q, Interlaces S f v Prod.fst F (windowPoints M z) (V z) (U z) ∧
        (acceptedSet S v Prod.fst (windowPoints M z) (U z)).Finite := by
  let V (z : WindowCode) (t : ℝ) :=
    if t = v then finiteTerminal S f F v (readWindow M z) else replayPost S f F (readWindow M z) t
  let U (z : WindowCode) := replayPre S f F (readWindow M z)
  refine ⟨V,U,?_,?_⟩
  · simp only [V,ite_true]
    exact readWindow_measurable (finiteTerminal S f F v) hcalc
  filter_upwards [record_times J] with z h
  have timed : ∀ p ∈ readWindow M z, p.1 ∈ Ioc 0 v := h
  have ord := readWindow_ordered M z
  have eq : V z = replayPost S f F (readWindow M z) := by
    funext t
    by_cases ht : t = v
    · subst t
      simp only [V,ite_true,finiteTerminal,if_pos (And.intro ord timed)]
      exact (replay_terminal S f F timed).symm
    · exact if_neg ht
  rw [eq]
  exact replay_interlaces S f F flow hv ord timed

/-- One window and one measurable terminal state, simultaneous for
all nonnegative test vectors. The count laws, interlacing and agreement
are constructed here from the original Poisson input on arbitrary Ω. -/
theorem finite_window_correlation (hv : 0 < v) (hl : 0 < l)
    (I : Dual.Input P ((volume.restrict (Ioc 0 v)).prod η) A)
    (flow : FlowOn v F) (hcalc : MeasurableConstruction S f F v)
    {B : Set M} (mb : MeasurableSet B) (fb : η B ≠ ∞) :
    ∃ Y : Ω → State d, Measurable Y ∧
      (∀ x y : State d, 0 ≤ covariance (fun ω => test l x (Y ω)) (fun ω => test l y (Y ω)) P) ∧
      ∀ᵐ ω ∂P, ∃ V U : ℝ → State d,
        Interlaces S f v Prod.fst F ((univ ×ˢ B) ∩ A ω) V U ∧
        (acceptedSet S v Prod.fst ((univ ×ˢ B) ∩ A ω) U).Finite ∧ Y ω = V v := by
  let W : Set (ℝ × M) := univ ×ˢ B
  have mw : MeasurableSet W := MeasurableSet.univ.prod mb
  have fw : ((volume.restrict (Ioc 0 v)).prod η) W ≠ ∞ := by
    unfold W
    rw [Measure.prod_prod,Measure.restrict_apply_univ,Real.volume_Ioc]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top fb
  have changeLaw : ((volume.restrict (Ioc 0 v)).prod η).restrict W =
      (volume.restrict (Ioc 0 v)).prod (η.restrict B) := by
    unfold W
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  have simple := poisson_time_simple I
  obtain ⟨mr,rep⟩ := windowRecord_exact I simple mw fw
  obtain ⟨J⟩ := window_input I simple mw fw
  rw [changeLaw] at J
  let R := windowRecord I W
  letI : IsProbabilityMeasure (P.map (windowRecord I W)) :=
    ⟨by rw [Measure.map_apply mr MeasurableSet.univ,preimage_univ,measure_univ]⟩
  obtain ⟨V,U,hm,h⟩ := replay_on_records S f F flow hv hcalc J
  refine ⟨fun ω => V (R ω) v,hm.comp mr,?_,?_⟩
  · intro x y
    exact recorded_poisson_correlation mr hv hl J S f F V U hm
      (h.mono fun _ a => a.1) (h.mono fun _ a => a.2) (ae_of_all _ (fun _ => rfl)) x y
  filter_upwards [rep,ae_of_ae_map mr.aemeasurable h] with ω he hp
  change ∃ X T : ℝ → State d, Interlaces S f v Prod.fst F (W ∩ A ω) X T ∧
    (acceptedSet S v Prod.fst (W ∩ A ω) T).Finite ∧ V (R ω) v = X v
  rw [← he]
  exact ⟨V (R ω),U (R ω),hp.1,hp.2,rfl⟩

end SHEUnified
