import Actual.WhiteFuture
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable [IsProbabilityMeasure P] (W : WhiteNoise P F)
    {Λ : Type*} [l : MeasurableSpace Λ] {Q : Measure Λ} [IsProbabilityMeasure Q]
    {J : Filtration ℝ≥0 l} (V : WhiteNoise Q J)
variable {X : Λ → State} (hx : Measurable X) (hv : ∀ t, now X t ≤ J t)

theorem coupled_fst : (coupled W V X).map Prod.fst = P := Measure.fst_compProd _ _

theorem coupled_preserves : MeasurePreserving (outcome (coupled W V X))
    (extended (coupled W V X)) P := preserves (coupled_fst W V)

variable [F.IsComplete P] [F.IsRightContinuous]

include hx hv in
theorem coupled_indep (t : ℝ≥0) :
    Indep (joined (coupled W V X) F t)
      ((futureNoise W.value t).comap (outcome (coupled W V X))) (extended (coupled W V X)) := by
  rw [Indep_iff]
  rintro S _ hs ⟨D,hd,rfl⟩
  let M := coupled W V X
  have hn : NullMeasurableSet (show Set (Ω × State) from S) M := (joined M F).le t S hs
  obtain ⟨A,ha,he⟩ := hn
  have he' : S =ᵐ[extended M] (show Set (Extension M) from A) := he
  have hc : MeasurableSet[joined M F t] A :=
    (aug_filter (P:=extended M) (joined M F) t) _ ⟨S,hs,he'.symm⟩
  have hd' := white_future_le W t _ hd
  have hd'' : outcome M ⁻¹' D =ᵐ[extended M] outcome M ⁻¹' D := ae_of_all _ fun _ => Iff.rfl
  have heD : extended M (outcome M ⁻¹' D) = P D :=
    (Measure.map_apply (μ:=extended M) (meas_outcome M) hd').symm.trans
      (DFunLike.congr_fun (coupled_preserves W V (X:=X)).map_eq D)
  rw [measure_congr (he'.inter hd''),measure_congr he',heD]
  exact section_factor W V hx hv t ha hc hd

include hx hv in
def carry_white : WhiteNoise (extended (coupled W V X)) (joined (coupled W V X) F) where
  value A := W.value A ∘ outcome (coupled W V X)
  measurable A := (W.measurable A).comp (meas_outcome _)
  gaussian n A c := by
    obtain ⟨v,he,hl⟩ := W.gaussian n A c
    refine ⟨v,he,?_⟩
    change (extended (coupled W V X)).map
      ((fun ω => ∑ i, c i * W.value (A i) ω) ∘ outcome (coupled W V X)) = _
    have hm : Measurable (fun ω => ∑ i, c i * W.value (A i) ω) :=
      Finset.measurable_fun_sum _ fun i _ => measurable_const.mul (W.measurable _)
    rw [← Measure.map_map hm (meas_outcome _),(coupled_preserves W V).map_eq,hl]
  past t A ha := (W.past t A ha).comp (Measurable.of_comap_le (embed_past _ F t))
  future t := by
    have h := coupled_indep W V hx hv t
    unfold futureNoise at h ⊢
    rw [MeasurableSpace.comap_iSup] at h
    simp_rw [MeasurableSpace.comap_comp] at h
    exact h

end SHEClosed.Actual.Tight
