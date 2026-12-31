import Unified.ResolveIteration
import Mathlib.Probability.ConditionalExpectation

/-! Conditional expectations given the full driver at a deterministic cut. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple

variable {Ω Δ : Type*} {H N U L : MeasurableSpace Ω} [m : MeasurableSpace Ω] [d : MeasurableSpace Δ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Δ} [IsProbabilityMeasure Q]
    {X Y : Δ → Ω}

def oneOn (A : Set Ω) : Ω → ℝ := A.indicator fun _ => 1

lemma int_oneOn {A : Set Ω} (ha : MeasurableSet A) : Integrable (oneOn A) P :=
  (integrable_const 1).indicator ha

omit [IsProbabilityMeasure P] in
lemma set_oneOn {A : Set Ω} (ha : MeasurableSet A) (B : Set Ω) :
    (∫ ω in B, oneOn A ω ∂P) = P.real (B ∩ A) := by
  rw [oneOn,setIntegral_indicator ha,setIntegral_const,smul_eq_mul,mul_one]

def rectangles (H U : MeasurableSpace Ω) : Set (Set Ω) :=
  {s | ∃ A B, MeasurableSet[H] A ∧ MeasurableSet[U] B ∧ s = A ∩ B}

omit m in
theorem rect_pi (H U : MeasurableSpace Ω) : IsPiSystem (rectangles H U) := by
  rintro s ⟨A,B,ha,hb,rfl⟩ t ⟨C,D,hc,hd,rfl⟩ _
  exact ⟨A ∩ C,B ∩ D,ha.inter hc,hb.inter hd,by grind⟩

omit m in
theorem rect_gen (H U : MeasurableSpace Ω) :
    H ⊔ U = MeasurableSpace.generateFrom (rectangles H U) := by
  apply le_antisymm
  · apply sup_le
    · intro A hA
      exact MeasurableSpace.measurableSet_generateFrom
        (show A ∈ rectangles H U from ⟨A,univ,hA,.univ,(inter_univ _).symm⟩)
    · intro B hB
      exact MeasurableSpace.measurableSet_generateFrom
        (show B ∈ rectangles H U from ⟨univ,B,.univ,hB,(univ_inter _).symm⟩)
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨A,B,hA,hB,rfl⟩
  exact MeasurableSet.inter ((le_sup_left : H ≤ H ⊔ U) _ hA) ((le_sup_right : U ≤ H ⊔ U) _ hB)

omit [IsProbabilityMeasure P] in
theorem rect_integral (hh : H ≤ m) (hu : U ≤ m) {f g : Ω → ℝ}
    (hf : Integrable f P) (hg : Integrable g P)
    (he : ∀ A B, MeasurableSet[H] A → MeasurableSet[U] B →
      (∫ ω in A ∩ B, f ω ∂P) = ∫ ω in A ∩ B, g ω ∂P) :
    ∀ S, MeasurableSet[H ⊔ U] S → (∫ ω in S, f ω ∂P) = ∫ ω in S, g ω ∂P := by
  have ha : H ⊔ U ≤ m := sup_le hh hu
  have h : (∫ ω, f ω ∂P) = ∫ ω, g ω ∂P := by simpa using he univ univ .univ .univ
  refine @MeasurableSpace.induction_on_inter Ω (H ⊔ U)
    (fun s _ => (∫ ω in s, f ω ∂P) = ∫ ω in s, g ω ∂P) _ (rect_gen H U)
    (rect_pi H U) (by simp) ?_ ?_ ?_
  · rintro _ ⟨A,B,hA,hB,rfl⟩
    exact he A B hA hB
  · intro s hs ih
    rw [setIntegral_compl (ha s hs) hf,setIntegral_compl (ha s hs) hg,h,ih]
  · intro s hd hs ih
    simp only [integral_iUnion (fun i => ha _ (hs i)) hd hf.integrableOn,
      integral_iUnion (fun i => ha _ (hs i)) hd hg.integrableOn,ih]

lemma independent_integral (hh : H ≤ m) (hu : U ≤ m) (hi : Indep H U P)
    {f : Ω → ℝ} (hf : Integrable f P) (hm : Measurable[H] f)
    {A B : Set Ω} (ha : MeasurableSet[H] A) (hb : MeasurableSet[U] B) :
    (∫ ω in A ∩ B, f ω ∂P) = P.real B * ∫ ω in A, f ω ∂P := by
  have he := condExp_indep_eq hh hu (hm.indicator ha).stronglyMeasurable hi
  have e := setIntegral_condExp hu (hf.indicator (hh _ ha)) hb
  rw [integral_congr_ae (ae_restrict_of_ae he), setIntegral_const, smul_eq_mul,
    integral_indicator (hh _ ha),setIntegral_indicator (hh _ ha), inter_comm] at e
  exact e.symm

theorem condExp_of_past_cut (hh : H ≤ m) (hu : U ≤ m) (hn : N ≤ m)
    (hi : Indep H U P) (hL : L ≤ H ⊓ N) (hc : N ≤ L ⊔ U)
    {f : Ω → ℝ} (hf : Integrable f P) (hm : Measurable[H] f) :
    P[f | N] =ᵐ[P] P[f | L] := by
  have hl : L ≤ m := hL.trans (inf_le_left.trans hh)
  have hk : Measurable[H] (P[f | L]) :=
    stronglyMeasurable_condExp.measurable.mono (hL.trans inf_le_left) le_rfl
  refine (ae_eq_condExp_of_forall_setIntegral_eq hn hf
    (fun _ _ _ => integrable_condExp.integrableOn) ?_
    ((stronglyMeasurable_condExp.mono (hL.trans inf_le_right)).aestronglyMeasurable)).symm
  intro S hs _
  refine rect_integral hl hu integrable_condExp hf ?_ S (hc S hs)
  intro A B ha hb
  rw [independent_integral hh hu hi integrable_condExp hk (hL _ ha).1 hb,
    independent_integral hh hu hi hf hm (hL _ ha).1 hb,
    setIntegral_condExp hl hf ha]

theorem past_condExp (hh : H ≤ m) (hu : U ≤ m) (hn : N ≤ m)
    (hi : Indep H U P) (hc : N ≤ (H ⊓ N) ⊔ U)
    {f : Ω → ℝ} (hf : Integrable f P) (hm : Measurable[H] f) :
    P[f | N] =ᵐ[P] P[f | H ⊓ N] :=
  condExp_of_past_cut hh hu hn hi le_rfl hc hf hm

end Unified.Couple
