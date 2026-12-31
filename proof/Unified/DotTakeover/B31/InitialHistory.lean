import Unified.DotTakeover.B31.Base
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.Probability.Kernel.CondDistrib
import Mathlib.Probability.Independence.Basic

/-! Partial result for initial-past-power-law-proof.
H can be the identity to the original space equipped only with the initial
sigma field. Only the output record E needs to be standard Borel. -/
open MeasureTheory ProbabilityTheory Set Filter MeasurableSpace
open scoped NNReal ENNReal
noncomputable section
namespace SHEUnified.Group11.History
variable {Ω B E : Type*} [m : MeasurableSpace Ω] [mB : MeasurableSpace B]
  [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
  {P : Measure Ω} [IsProbabilityMeasure P] {H : Ω → B} {Y : Ω → E}

/-- A single measurable graph may include the start, the density class,
and pathwise limits along a previously selected countable grid. -/
theorem graph (hH : Measurable H) (hY : Measurable Y)
    {G : Set (B × E)} (hG : MeasurableSet G)
    (hg : ∀ᵐ ω ∂P, (H ω, Y ω) ∈ G) :
    ∀ᵐ b ∂P.map H, ∀ᵐ y ∂condDistrib Y H P b, (b,y) ∈ G := by
  apply Measure.ae_ae_of_ae_compProd (p:=fun p => p ∈ G)
  rw [compProd_map_condDistrib hH.aemeasurable hY.aemeasurable]
  exact (ae_map_iff (hH.prodMk hY).aemeasurable hG).mpr hg

theorem start (hH : Measurable H) (hY : Measurable Y)
    {read : E → FiniteMeasure ℝ} {ξ : B → FiniteMeasure ℝ}
    (hr : Measurable read) (hξ : Measurable ξ)
    (hi : ∀ᵐ ω ∂P, read (Y ω) = ξ (H ω)) :
    ∀ᵐ b ∂P.map H, ∀ᵐ y ∂condDistrib Y H P b, read y = ξ b := by
  letI : BorelSpace (FiniteMeasure ℝ) := Unified.Theory15.stateBorel
  letI : SecondCountableTopology (FiniteMeasure ℝ) := Unified.Theory15.stateSecondCountable
  exact graph (G:={p | read p.2 = ξ p.1}) hH hY
    (measurableSet_eq_fun (hr.comp measurable_snd) (hξ.comp measurable_fst)) hi

variable {F : Filtration ℝ≥0 m} {N : MeasurableSpace Ω} {t : ℝ≥0}

/-- Conditional factorisation. The future factor is the original
probability, so this also retains the driver law with A = univ. -/
theorem rectangle (hH : Measurable[F 0] H) (hY : Measurable[m] Y)
    (ind : Indep (F t) N P) {A D : Set E}
    (hA : MeasurableSet A) (hD : MeasurableSet D)
    (past : MeasurableSet[F t] (Y ⁻¹' A)) (future : MeasurableSet[N] (Y ⁻¹' D)) :
    ∀ᵐ b ∂(@Measure.map Ω B m mB H P), condDistrib Y H P b (A ∩ D) =
      condDistrib Y H P b A * P (Y ⁻¹' D) := by
  letI : MeasurableSpace Ω := m
  have hm : Measurable[m] H := hH.mono (F.le 0) le_rfl
  have mA := (condDistrib Y H P).measurable_coe hA
  have mAD := (condDistrib Y H P).measurable_coe (hA.inter hD)
  refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite
    (μ:=@Measure.map Ω B m mB H P) (g:=fun b => condDistrib Y H P b A * P (Y ⁻¹' D))
    mAD (mA.mul measurable_const) (fun U hU _ => ?_)
  rw [lintegral_mul_const _ mA, setLIntegral_map hU mAD hm, setLIntegral_map hU mA hm,
    setLIntegral_preimage_condDistrib hm hY.aemeasurable (hA.inter hD) hU,
    setLIntegral_preimage_condDistrib hm hY.aemeasurable hA hU, preimage_inter, ← inter_assoc]
  exact (Indep_iff (F t) N P).mp ind _ _ ((F.mono bot_le _ (hH hU)).inter past) future

theorem generators (hH : Measurable[F 0] H) (hY : Measurable[m] Y)
    (ind : Indep (F t) N P) (A D : ℕ → Set E)
    (mA : ∀ i, MeasurableSet (A i)) (mD : ∀ j, MeasurableSet (D j))
    (pA : IsPiSystem (range A)) (pD : IsPiSystem (range D))
    (past : ∀ i, MeasurableSet[F t] (Y ⁻¹' A i))
    (future : ∀ j, MeasurableSet[N] (Y ⁻¹' D j)) :
    ∀ᵐ b ∂(@Measure.map Ω B m mB H P),
      Indep (generateFrom (range A)) (generateFrom (range D)) (condDistrib Y H P b) ∧
      ∀ j, condDistrib Y H P b (D j) = P (Y ⁻¹' D j) := by
  letI : MeasurableSpace Ω := m
  have d : ∀ᵐ b ∂(@Measure.map Ω B m mB H P), ∀ j, condDistrib Y H P b (D j) = P (Y ⁻¹' D j) := by
    apply ae_all_iff.mpr
    intro j
    have hu : MeasurableSet[F t] (Y ⁻¹' (univ : Set E)) := by simp
    simpa using rectangle (m:=m) (N:=N) (F:=F) (t:=t) (P:=P) hH hY ind MeasurableSet.univ (mD j) hu (future j)
  have e := ae_all_iff.mpr fun i => ae_all_iff.mpr fun j =>
    rectangle (m:=m) (N:=N) (F:=F) (t:=t) (P:=P) hH hY ind (mA i) (mD j) (past i) (future j)
  filter_upwards [d,e] with b hb he
  refine ⟨IndepSets.indep' ?_ ?_ pA pD ((IndepSets_iff _ _ _).mpr ?_),hb⟩
  · rintro _ ⟨i,rfl⟩
    exact mA i
  · rintro _ ⟨j,rfl⟩
    exact mD j
  · rintro _ _ ⟨i,rfl⟩ ⟨j,rfl⟩
    rw [hb j]
    exact he i j

end SHEUnified.Group11.History
