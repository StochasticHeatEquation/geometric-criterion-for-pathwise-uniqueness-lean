import Unified.CoupleWhitePaths
import Mathlib.MeasureTheory.SetAlgebra

/-! Pullback of the compensated Poisson equation across filtered spaces.
A countable generating algebra on finite windows turns individual count
equalities into simultaneous agreement of the full random measures. -/
open MeasureTheory MeasurableSpace Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
open Stable
variable {Ω Δ : Type*} [m : MeasurableSpace Ω] [m' : MeasurableSpace Δ]
    {P : Measure Ω} {Q : Measure Δ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 m'}
    {f : Δ → Ω} {a : Index} {D : MarkedPRM a P F} {E : MarkedPRM a Q G}
    {H : Ω × Point → ℝ} {I : ℝ≥0 → Ω → ℝ}
    {γ : ℝ} {μ : FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω}

theorem jump_measure_eq (hf : MeasurePreserving f Q P)
    (he : ∀ A, (fun ω => D.count A (f ω)) =ᵐ[Q] E.count A) :
    ∀ᵐ ω ∂Q, D.N (f ω) = E.N ω := by
  let C := generateSetAlgebra (countableGeneratingSet Point)
  have hc : C.Countable := countable_generateSetAlgebra countable_countableGeneratingSet
  have ha : IsSetAlgebra C := isSetAlgebra_generateSetAlgebra
  have hg : (inferInstance : MeasurableSpace Point) = generateFrom C := by
    unfold C
    rw [generateFrom_generateSetAlgebra_eq,generateFrom_countableGeneratingSet]
  have hm (S) (hs : S ∈ C) : MeasurableSet S := by
    exact hg.ge _ (measurableSet_generateFrom hs)
  have hwindow (A : Window a) : ∀ᵐ ω ∂Q,
      (D.N (f ω)).restrict A.carrier = (E.N ω).restrict A.carrier := by
    have heq : ∀ᵐ ω ∂Q, ∀ S ∈ C, (D.N (f ω)).restrict A.carrier S =
        (E.N ω).restrict A.carrier S := by
      apply (ae_ball_iff hc).mpr
      intro S hs
      let W := A.take S (hm S hs)
      filter_upwards [hf.quasiMeasurePreserving.ae (D.version W),he W,E.version W]
        with ω hD hω hE
      rw [Measure.restrict_apply (hm S hs),Measure.restrict_apply (hm S hs),inter_comm]
      exact hD.trans ((congrArg Nat.cast hω).trans hE.symm)
    filter_upwards [heq,hf.quasiMeasurePreserving.ae (MarkedPRM.CountProof.N_fin D A)] with ω hω hfin
    have : IsFiniteMeasure ((D.N (f ω)).restrict A.carrier) := isFiniteMeasure_restrict.mpr hfin
    exact ext_of_generate_finite C hg (fun _ h _ k _ => ha.inter_mem h k) hω (hω _ ha.univ_mem)
  filter_upwards [ae_all_iff.mpr fun n => hwindow (exhaustion a n)] with ω hw
  have h := (Measure.restrict_iUnion_congr (s := spanningSets (intensity a))
    (μ := D.N (f ω)) (ν := E.N ω)).mpr hw
  simpa only [iUnion_spanningSets,Measure.restrict_univ] using h

theorem jump_integral_lift (hf : MeasurePreserving f Q P)
    (he : ∀ A, (fun ω => D.count A (f ω)) =ᵐ[Q] E.count A)
    {J : Ω → Point → ℝ} (hi : Stable.IsIntegral D J I) :
    Stable.IsIntegral E (fun ω => J (f ω)) (fun t ω => I t (f ω)) := by
  intro T ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hi T ε hε)
    (fun _ => bot_le) ?_
  intro n
  refine le_trans ?_ (hf.measure_preimage_le _)
  apply measure_mono_ae
  filter_upwards [jump_measure_eq hf he] with ω hw
  rintro ⟨t,ht,hlt⟩
  exact ⟨t,ht,by rw [hw]; exact hlt⟩

theorem marked_pred_lift (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (h : MarkedPredictable F H) : MarkedPredictable G (fun z => H (f z.1,z.2)) := by
  have hp := Measurable.comp h (pred_prod_lift (E := ℝ × ℝ) ha)
  exact hp

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] in
theorem local_cost_lift (hf : MeasurePreserving f Q P) (h : LocalCost a P H) :
    LocalCost a Q (fun z => H (f z.1,z.2)) := fun T => hf.quasiMeasurePreserving.ae (h T)

variable [F.IsComplete P] [G.IsComplete Q] [G.IsRightContinuous]

theorem compensated_lift (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (he : ∀ A, (fun ω => D.count A (f ω)) =ᵐ[Q] E.count A)
    (hi : Compensated D H I) :
    Compensated E (fun z => H (f z.1,z.2)) (fun t ω => I t (f ω)) := by
  have hm := marked_pred_lift ha hi.predictable
  have hc := local_cost_lift hf hi.localCost
  have hu := jump_integral_lift hf he hi.isIntegral
  exact Stable.IsIntegral.compensated (g := fun z => H (f z.1,z.2)) hu hm hc

theorem jump_lift (hf : MeasurePreserving f Q P)
    (ha : ∀ t, @Measurable Δ Ω (G t) (F t) f)
    (he : ∀ A, (fun ω => D.count A (f ω)) =ᵐ[Q] E.count A)
    (h : LocalSolution D γ μ X u) :
    LocalSolution E γ μ (fun t ω => X t (f ω)) (fun t ω => u t (f ω)) := by
  refine ⟨h.admissible,h.nonzero,pathData_lift hf ha h.paths,?_⟩
  intro φ hφ
  obtain ⟨hint,J,hJ,hd⟩ := h.equation φ hφ
  exact ⟨hint,fun t ω => J t (f ω),compensated_lift hf ha he hJ,
    hf.quasiMeasurePreserving.ae hd⟩

end Unified.Couple
#print axioms Unified.Couple.jump_measure_eq
#print axioms Unified.Couple.jump_integral_lift
#print axioms Unified.Couple.compensated_lift
#print axioms Unified.Couple.jump_lift
