import G19StripGraph

open MeasureTheory Set Filter SheTheorem Unified
open scoped NNReal ENNReal Topology InnerProductSpace

noncomputable section
namespace SHEUnified.Group19.Killed
open DotIntegrals.Future

universe v
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {t T : ℝ≥0} {C : Set Ω} {Θ : Ω → Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H K : Integrand Ω E} {a : Stable.Index} [IsProbabilityMeasure P]

/-- Generalized from the full-plane arguments in CausalVersion14. The target
can be either the strip Hilbert space or the one dimensional mass read. -/
def Everywhere (P : Measure Ω) (H K : Integrand Ω E) :=
  ∀ᵐ z : Ω × ℝ × ℝ ∂P.prod volume, H z.2.1.toNNReal z.1 z.2.2 = K z.2.1.toNNReal z.1 z.2.2

theorem Everywhere.swap (h : Everywhere P H K) :
    ∀ᵐ z : ℝ × Ω × ℝ ∂(volume : Measure ℝ).prod (P.prod volume),
      H z.1.toNNReal z.2.1 z.2.2 = K z.1.toNNReal z.2.1 z.2.2 := by
  have h₁ := measurePreserving_prodAssoc (volume : Measure ℝ) P (volume : Measure ℝ)
  have h₂ := measurePreserving_prodAssoc P (volume : Measure ℝ) (volume : Measure ℝ)
  have h₃ := (Measure.measurePreserving_swap (μ:=(volume : Measure ℝ)) (ν:=P)).prod
    (MeasurePreserving.id (volume : Measure ℝ))
  have hp := h₂.comp (h₃.comp (MeasurePreserving.symm _ h₁))
  exact hp.quasiMeasurePreserving.ae h

theorem Everywhere.marked (p : Tail.Pred F H) (q : Tail.Pred F K) (h : Everywhere P H K) (α : Stable.Index) :
    ∀ᵐ z : Ω × Stable.Point ∂P.prod (Stable.intensity α),
      H z.2.1 z.1 z.2.2.1 = K z.2.1 z.1 z.2.2.1 := by
  let f := fun z : Ω × Stable.Point => (z.1,((z.2.1:ℝ),z.2.2.1))
  have hf : Measurable f := by unfold f; fun_prop
  have hm : MeasurableSet {z : Ω × Stable.Point |
      H z.2.1 z.1 z.2.2.1 = K z.2.1 z.1 z.2.2.1} := by
    simpa only [Function.comp_def,f,Real.toNNReal_coe] using
      measurableSet_eq_fun (p.meas.comp hf) (q.meas.comp hf)
  rw [Measure.ae_prod_iff_ae_ae hm]
  filter_upwards [Measure.ae_ae_of_ae_prod h] with ω hw
  have emb := NNReal.isEmbedding_coe.measurableEmbedding
    (by rw [NNReal.range_coe]; exact measurableSet_Ici)
  let dt := (volume : Measure ℝ).comap NNReal.toReal
  have hdt : QuasiMeasurePreserving NNReal.toReal dt volume :=
    ⟨emb.measurable.aemeasurable,by
      unfold dt
      rw [emb.map_comap]
      exact Measure.absolutelyContinuous_of_le Measure.restrict_le_self⟩
  have hm' : Measurable (fun p : Stable.Point => (ω,p)) := measurable_const.prodMk measurable_id
  have hsec : MeasurableSet {z : Stable.Point | H z.1 ω z.2.1 = K z.1 ω z.2.1} :=
    hm' hm
  change ∀ᵐ z : Stable.Point ∂dt.prod ((volume : Measure ℝ).prod (Stable.marks α)),
    H z.1 ω z.2.1 = K z.1 ω z.2.1
  refine (Measure.ae_prod_iff_ae_ae (μ := dt)
    (ν := (volume : Measure ℝ).prod (Stable.marks α))
    (p := fun z : Stable.Point => H z.1 ω z.2.1 = K z.1 ω z.2.1) hsec).mpr ?_
  change ∀ᵐ z : ℝ × ℝ ∂(volume : Measure ℝ).prod volume,
    H z.1.toNNReal ω z.2 = K z.1.toNNReal ω z.2 at hw
  filter_upwards [hdt.ae (Measure.ae_ae_of_ae_prod hw)] with s hs
  have h' : ∀ᵐ y : ℝ ∂volume, H s ω y = K s ω y := by
    simpa only [Real.toNNReal_coe] using hs
  exact (Measure.quasiMeasurePreserving_fst
    (μ := (volume : Measure ℝ)) (ν := Stable.marks α)).ae h'


variable [F.IsRightContinuous] [F.IsComplete P] {ι : Type*} [Countable ι]

def whiteGraph (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E) (t T : ℝ≥0) : Graph Ω E :=
  fun A M => ∃ (p : Tail.Pred F A) (l : ∀ᵐ w ∂P, Tail.clock 2 t T A w ≠ ∞),
    Tail.Walsh W b p l M

def markedGraph (D : Stable.MarkedPRM a P F) (b : HilbertBasis ι ℝ E)
    (t T : ℝ≥0) : Graph Ω E :=
  fun A M => Tail.Pred F A ∧ Tail.Jump b D A t T univ M

theorem white_det (W : WhiteNoise P F) (b : HilbertBasis ι ℝ E) :
    Determined P t T (whiteGraph W b t T) := by
  rintro A B M N he ⟨p,l,j⟩ ⟨q,k,n⟩
  have hs : Everywhere P (Tail.window t T A) (Tail.window t T B) := allWindow p q he
  have eq (i : ι) : ∀ᵐ w ∂P, ∀ s,
      Tail.gaussCoord W b p l i s w = Tail.gaussCoord W b q k i s w := by
    have hc := SHEG14.Restrict.local_congr_ae W
      ((Tail.component_pred b p i).timeWindow t T)
      ((Tail.component_pred b q i).timeWindow t T)
      (Tail.gaussCoord_local b l i) (Tail.gaussCoord_local b k i) (by
        filter_upwards [hs.swap] with z hz
        by_cases h : z.1.toNNReal ∈ Ioc t T
        · simp only [Tail.window,if_pos h] at hz
          simp only [timeWindow,Tail.component,if_pos h,hz]
        · simp [timeWindow,h])
    filter_upwards [hc] with w hw s
    exact congrArg (Real.sqrt 2 * ·) (hw s)
  filter_upwards [j.2.2,n.2.2,ae_all_iff.mpr eq] with w hj hn hi
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,hj,hn,hi]

theorem marked_det (D : Stable.MarkedPRM a P F) (b : HilbertBasis ι ℝ E) :
    Determined P t T (markedGraph D b t T) := by
  rintro A B M N he ⟨p,j⟩ ⟨q,n⟩
  have hs : Everywhere P (Tail.window t T A) (Tail.window t T B) := allWindow p q he
  have wp : Tail.Pred F (Tail.window t T A) := by
    simpa only [unmask] using p.mask_window (show MeasurableSet[F t] (univ : Set Ω) from .univ) T
  have wq : Tail.Pred F (Tail.window t T B) := by
    simpa only [unmask] using q.mask_window (show MeasurableSet[F t] (univ : Set Ω) from .univ) T
  have j' : Tail.Jump b D B t T univ M := by
    refine ⟨j.1,j.2.1,fun i => ?_⟩
    apply (j.2.2 i).congr_field (n.2.2 i).predictable
    filter_upwards [hs.marked wp wq a] with z hz
    by_cases hz' : z.2.1 ∈ Ioc t T
    · simp only [Tail.window,if_pos hz'] at hz
      simp [Stable.markedSlice,Set.mem_preimage,hz',Tail.component,hz]
    · simp [Stable.markedSlice,Set.mem_preimage,hz']
  exact (j'.unique n).mono fun _ h => h T

theorem white_rule {W : WhiteNoise P F} (b : HilbertBasis ι ℝ E)
    (R : Restriction P F t T C Θ) (noise : SameWhite W t T C Θ) :
    RestrictedRule P F C Θ t T 2 (operatorAt P t T (whiteGraph W b t T)) := by
  refine rule_from_graph (by norm_num) R (white_det W b) ?_
  intro A h hf
  obtain ⟨hp,hu,M,L,j,k,e⟩ := restricted_future_white R noise b h hf
  exact ⟨M,L,⟨h,hf,j⟩,⟨hp,hu,k⟩,e⟩

theorem marked_rule {D : Stable.MarkedPRM a P F} (b : HilbertBasis ι ℝ E)
    (R : Restriction P F t T C Θ) (noise : SameMarks D t T C Θ) :
    RestrictedRule P F C Θ t T a.val (operatorAt P t T (markedGraph D b t T)) := by
  refine rule_from_graph (zero_lt_one.trans a.property.1) R (marked_det D b) ?_
  intro A h hf
  obtain ⟨hp,_,M,L,j,k,e⟩ := restricted_future_jump R noise b h hf
  exact ⟨M,L,⟨h,j⟩,⟨hp,k⟩,e⟩

end SHEUnified.Group19.Killed
end
