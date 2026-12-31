import Actual.Causal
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

def joinedKernel (X : Λ → State) : Kernel Ω State :=
  (condDistrib X (totalWhite V) Q).comap (totalWhite W) (total_meas W)

instance joined_markov (X : Λ → State) : IsMarkovKernel (joinedKernel W V X) := by
  unfold joinedKernel
  infer_instance

abbrev coupled (X : Λ → State) : Measure (Ω × State) := P.compProd (joinedKernel W V X)

@[instance_reducible] def plain (F : Filtration ℝ≥0 m) (t : ℝ≥0) :=
  (F t).comap (Prod.fst : Ω × State → Ω) ⊔ now Prod.snd t

theorem plain_le (F : Filtration ℝ≥0 m) (t : ℝ≥0) :
    plain F t ≤ (inferInstance : MeasurableSpace (Ω × State)) :=
  sup_le ((MeasurableSpace.comap_mono (F.le t)).trans measurable_fst.comap_le)
    ((before_cont t).measurable.comp measurable_snd).comap_le

include hx hv in
theorem section_meas [F.IsComplete P] (t : ℝ≥0) (A : Set (Ω × State))
    (ha : MeasurableSet[plain F t] A) :
    Measurable[F t] (fun ω => joinedKernel W V X ω (Prod.mk ω ⁻¹' A)) := by
  refine sup_induction (G:=(F t).comap Prod.fst) (H:=now Prod.snd t)
    (C:=fun S => Measurable[F t] (fun ω => joinedKernel W V X ω (Prod.mk ω ⁻¹' S)))
    ?_ ?_ ?_ ?_ A ha
  · simp
  · rintro _ _ ⟨D,hd,rfl⟩ ⟨U,hu,rfl⟩
    let B := before t ⁻¹' U
    have h := causal W V hx t ((before_cont t).measurable hu) (hv t _ ⟨U,hu,rfl⟩)
    have hm : Measurable[F t] (fun ω => joinedKernel W V X ω B) := by
      convert h.ennreal_ofReal using 1
      funext ω
      exact (ENNReal.ofReal_toReal (measure_ne_top (joinedKernel W V X ω) B)).symm
    convert hm.indicator hd using 1
    funext ω
    symm
    by_cases hw : ω ∈ D
    · rw [indicator_of_mem hw]
      congr 1
      ext z
      simp [B,hw]
    rw [indicator_of_notMem hw,show Prod.mk ω ⁻¹' (Prod.fst ⁻¹' D ∩
      (before t ∘ Prod.snd) ⁻¹' U) = ∅ by ext z; simp [hw],measure_empty]
  · intro B hb ih
    have he (ω : Ω) : joinedKernel W V X ω (Prod.mk ω ⁻¹' Bᶜ) =
        1 - joinedKernel W V X ω (Prod.mk ω ⁻¹' B) := by
      rw [preimage_compl,measure_compl ((plain_le F t B hb).preimage
        (show Measurable (Prod.mk ω : State → Ω × State) from measurable_const.prodMk measurable_id)) (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub ih
  intro f hd hf ih
  have he (ω : Ω) : joinedKernel W V X ω (Prod.mk ω ⁻¹' ⋃ i, f i) =
      ∑' i, joinedKernel W V X ω (Prod.mk ω ⁻¹' f i) := by
    rw [preimage_iUnion,measure_iUnion (fun i j hij => (hd hij).preimage _)
      (fun i => (plain_le F t (f i) (hf i)).preimage (show Measurable (Prod.mk ω : State → Ω × State) from measurable_const.prodMk measurable_id))]
  simp_rw [he]
  let : MeasurableSpace Ω := F t
  exact Measurable.tsum ih

end SHEClosed.Actual.Tight
