import Unified.Laplace30.OrderSides
import Unified.Laplace30.Line34Frame
import Unified.Theory10.Terminal

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16 ProbabilityTheory
open scoped NNReal ENNReal Topology Unified.Conv RealInnerProductSpace BoundedContinuousFunction
open Unified.Group16Stop Unified.LinearInputs16
open Unified.Couple.Lip (slice)
open Unified.Stable Unified.Theory10 SHEUnified.TriHeat
open Unified.Theory12 (response response_pred)
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity
open SHEUnified.TriHeat (input)
noncomputable section
namespace Unified.Laplace30.DualOrder.Line34
set_option maxHeartbeats 1600000
set_option maxRecDepth 8192
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {δ : Stable.Index} {D : MarkedPRM δ P F} {γ : ℝ} {b : Local16.Strong.Fixed δ.val}
    {f g : ScalarField Ω} {S R T : ℝ≥0} {η M : ℝ} {ν : FiniteMeasure ℝ}
    {ok : RootAux.Admissible δ.val γ}

open Unified.Theory12 Unified.Theory12.DC30
variable {C : Theory12.DC30.Strip} {A : Set ℝ} {I : ℝ≥0 → Ω → ℝ}

/-- Time-space support of an unmarked density. The cap cuts the mark only. -/
def limited (T : ℝ≥0) (A : Set ℝ) (f : ScalarField Ω) : Prop :=
  ∀ t ω y, (t,y) ∉ Ioc 0 T ×ˢ A → f t ω y = 0

omit [F.IsComplete P] [F.IsRightContinuous] [IsProbabilityMeasure P] in
theorem pred_test (p : PredictableField F f) : testPred F (vecTest f) := by
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  exact Measurable.comp p (measurable_fst.prodMk measurable_snd.fst)

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem square_test (T : ℝ≥0) (A : Set ℝ) (p : PredictableField F f)
    (i : MemLp (plain f) 2 (baseMeasure P)) : testSquare P T A (vecTest f) := by
  let : SigmaFinite clockMeasure :=
    SigmaFinite.comap _ measurable_coe_nnreal_real.nullMeasurable
  let : SFinite timeSpace := by unfold timeSpace; infer_instance
  have h := strip_L2 (ν:=timeSpace) le_rfl i
  filter_upwards [h.integrable_sq.prod_right_ae] with ω hω
  have hm : Measurable (vecTest f ω) := (vec_meas (H:=f) p).comp measurable_prodMk_left
  exact ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hω).mono_measure
    Measure.restrict_le_self

omit m in
theorem stamp_eq (M : ℝ) (hs : limited T A f) :
    markPart T A (Ioc 0 M) (vecTest f) = stamped M f := by
  funext z
  rcases z with ⟨ω,t,y,r⟩
  by_cases ht : t ∈ Ioc 0 T
  · by_cases hy : y ∈ A
    · by_cases hr : r ∈ Ioc 0 M <;>
        simp [markPart,stamped,vecTest,markCut,Set.indicator,ht,hy,hr,mul_comm]
    have hz := hs t ω y (fun h => hy h.2)
    simp [markPart,stamped,vecTest,Set.indicator,hz]
  have hz := hs t ω y (fun h => ht h.1)
  simp [markPart,stamped,vecTest,Set.indicator,hz]

omit m in
theorem drift_eq (δ : Stable.Index) (M : ℝ) (hA : MeasurableSet A)
    (hT : C.T = Ioc 0 T) (hB : A ⊆ C.B) (hs : limited T A f) (ω : Ω) :
    tailDrift δ T A M (vecTest f) ω = high δ M * Theory12.average C.area (unmarked f) ω := by
  have he : timeSpace.restrict (Ioc 0 T ×ˢ A) = C.area.restrict (Ioc 0 T ×ˢ A) := by
    rw [Strip.area,hT,Measure.restrict_restrict (measurableSet_Ioc.prod hA),
      inter_eq_self_of_subset_left (show Ioc 0 T ×ˢ A ⊆ Ioc 0 T ×ˢ C.B from
        fun _ h => ⟨h.1,hB h.2⟩)]
    rfl
  unfold tailDrift
  rw [he]
  exact congrArg (high δ M * ·)
    (setIntegral_eq_integral_of_forall_compl_eq_zero (fun q hq => hs q.1 ω q.2 hq))

theorem small_read (hA : MeasurableSet A) (hm : 0 < M)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P))
    (hs : limited T A f)
    (hj : Compensated D (markPart T A (Ioc 0 M) (vecTest f)) I) :
    I T =ᵐ[P] ⇑(D.predictableIntegral (stamped_pred M p) (stamped_L2 δ hm p i)) := by
  obtain ⟨L⟩ := small_local hA hm (pred_test p) (square_test T A p i) δ
  have hcut : stopped (fun _ : Ω => (T : WithTop ℝ≥0)) (stamped M f) = stamped M f := by
    funext z
    by_cases h : z.2.1 ∈ Ioc 0 T
    · exact indicator_of_mem (show z ∈ untilSet (fun _ : Ω => (T : WithTop ℝ≥0)) from
        ⟨h.1,WithTop.coe_le_coe.mpr h.2⟩) _
    have hz := hs z.2.1 z.1 z.2.2.1 (fun ht => h ht.1)
    simp [stopped,untilSet,stamped,hz]
  rw [stamp_eq M hs] at L hj
  have hp := stamped_pred M p
  have hi := stamped_L2 δ hm p i
  have e := D.process_ae hp hi T
  rw [D.integral_congr _ _ hp hi (EventuallyEq.of_eq hcut)] at e
  exact (hj.isIntegral.localized_eq hp L T).trans ((D.localized_of_square hp L hi T).trans e)

theorem read_sub (hA : MeasurableSet A) (hm : 0 < M)
    (hT : C.T = Ioc 0 T) (hB : A ⊆ C.B)
    (p : PredictableField F f) (i : MemLp (plain f) 2 (baseMeasure P))
    (hs : limited T A f)
    (hj : Compensated D (markPart T A (Ioc 0 M) (vecTest f)) I) :
    (fun ω => I T ω - tailDrift δ T A M (vecTest f) ω) =ᵐ[P] ⇑(truncatedValue D C hm p i) := by
  let J := D.predictableIntegral (stamped_pred M p) (stamped_L2 δ hm p i)
  let G := driftLp (strip_L2 (DC30.strip_le C) i)
  filter_upwards [small_read hA hm p i hs hj,Lp.coeFn_sub J (high δ M • G),
    Lp.coeFn_smul (high δ M) G,(average_L2 (strip_L2 (DC30.strip_le C) i)).coeFn_toLp]
    with ω hi h1 h2 h3
  change I T ω - _ = (J - high δ M • G : Lp ℝ 2 P) ω
  change G ω = _ at h3
  rw [hi,drift_eq δ M hA hT hB hs,h1,Pi.sub_apply,h2,Pi.smul_apply,smul_eq_mul,h3]

end Unified.Laplace30.DualOrder.Line34
end
