import Unified.CoupleFiber
import Unified.CoupleDirac
import Unified.CoupleWhiteLaw
import Unified.CoupleJumpLaw

/-! Equal countable inputs imply agreement of all actual driver tests.
We use their joint laws with the input rather than a choice of versions
depending on the ambient filtration. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
universe u v w
variable {Ω : Type u} {Δ : Type v} {Γ : Type w} {E : Type*}
    {H : MeasurableSpace Ω} {A B N : MeasurableSpace Δ}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [c : MeasurableSpace Γ]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {X : Γ → Ω} {Y : Γ → Δ} {L : Ω → E} {K : Δ → E}


variable {S : Type*} [MeasurableSpace S] [StandardBorelSpace S] [Nonempty S]

lemma factor_input (hn : N ≤ d) (hle : n.comap K ≤ N)
    (hc : N ≤ augment Q (n.comap K)) {g : Δ → S} (hg : Measurable[N] g) :
    ∃ h : E → S, Measurable h ∧ g =ᵐ[Q] h ∘ K := by
  let e := Real.arctan ∘ embeddingReal S
  have em : MeasurableEmbedding e :=
    (Real.continuous_arctan.measurable.measurableEmbedding Real.arctan_injective).comp
      (measurableEmbedding_embeddingReal S)
  let f := e ∘ g
  have hi : Integrable f Q := (atan_L2 ((measurable_embeddingReal S).comp
    (hg.mono hn le_rfl))).integrable one_le_two
  have he := (same_projection hn hle hc hi).symm
  rw [condExp_of_stronglyMeasurable hn (em.measurable.comp hg).stronglyMeasurable hi] at he
  obtain ⟨k,hk,hke⟩ := (show Measurable[n.comap K] (Q[f|n.comap K]) from
    stronglyMeasurable_condExp.measurable).exists_eq_measurable_comp
  let b : ℝ → S := Function.extend e id (fun _ => Classical.arbitrary S)
  have hb : Measurable b := em.measurable_extend measurable_id measurable_const
  refine ⟨b ∘ k,hb.comp hk,?_⟩
  rw [hke] at he
  filter_upwards [he] with ω hw
  change g ω = b ((k ∘ K) ω)
  rw [← hw]
  exact (em.injective.extend_apply id (fun _ => Classical.arbitrary S) (g ω)).symm

omit [IsProbabilityMeasure P] [IsProbabilityMeasure R] in
theorem Fiber.observation (j : Fiber P Q R L K X Y)
    (hl : Measurable L) (hk : Measurable K) (hn : N ≤ d) (hle : n.comap K ≤ N)
    (hc : N ≤ augment Q (n.comap K)) {f : Ω → S} {g : Δ → S}
    (hf : Measurable f) (hg : Measurable[N] g)
    (he : P.map (fun ω => (L ω,f ω)) = Q.map (fun z => (K z,g z))) :
    g ∘ Y =ᵐ[R] f ∘ X := by
  obtain ⟨b,hb,hbe⟩ := factor_input hn hle hc hg
  have hp : ∀ᵐ z ∂P.map (fun ω => (L ω,f ω)), z.2 = b z.1 := by
    rw [he]
    exact (ae_map_iff (hk.prodMk (hg.mono hn le_rfl)).aemeasurable
      (measurableSet_eq_fun measurable_snd (hb.comp measurable_fst))).mpr hbe
  filter_upwards [j.left.quasiMeasurePreserving.ae
    (ae_of_ae_map (hl.prodMk hf).aemeasurable hp),j.right.quasiMeasurePreserving.ae hbe,
    j.agree] with z hz hy heq
  exact hy.trans ((congrArg b heq.symm).trans hz.symm)

open SheTheorem Stable
variable {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d}
    {a : Index} {W : WhiteNoise P F} {V : WhiteNoise Q G}
    {D : MarkedPRM a P F} {J : MarkedPRM a Q G} [G.IsComplete Q]


omit [IsProbabilityMeasure R] in
theorem Fiber.white_agree (j : Fiber P Q R (whiteCode W) (whiteCode V) X Y) (A : NoiseSet) :
    V.value A ∘ Y =ᵐ[R] W.value A ∘ X :=
  j.observation (measurable_whiteCode W) (measurable_whiteCode V) (whiteInput_le V)
    (whiteCode_le V) (whiteInput_le_augment V)
    (W.measurable A) (whiteInput_value V A) (whiteCode_joint_law W V A)

omit [IsProbabilityMeasure R] in
theorem Fiber.jump_agree (j : Fiber P Q R (jumpCode D) (jumpCode J) X Y) (A : Window a) :
    J.count A ∘ Y =ᵐ[R] D.count A ∘ X :=
  j.observation (measurable_jumpCode D) (measurable_jumpCode J) (jumpInput_le J)
    (jumpCode_le J) (jumpInput_le_augment J)
    (D.measurable A) (jumpInput_count J A) (jumpCode_count_law D J A)

end Unified.Couple
