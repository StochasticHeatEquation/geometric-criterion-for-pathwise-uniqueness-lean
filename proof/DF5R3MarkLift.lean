import DF5R3MarkExtension

open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre.DF5
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace SHEClosed.Actual.Tight MeasurableSpace
set_option maxHeartbeats 1400000

open Unified.Stable
namespace Lifting
open SHEUnified.Group11.Fibre.Mark

variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α : Index} (N : MarkedPRM α P F) {κ : Kernel Ω Duo} [IsMarkovKernel κ]

def Causal₂ (F : Filtration ℝ≥0 m) (κ : Kernel Ω Duo) : Prop :=
  ∀ t S, MeasurableSet[now₂ (id : Duo → Duo) t] S →
    Measurable[F t] (fun ω => κ ω S)

theorem causal_cuts₂
    (hb : ∀ u : ↥cuts, ∀ S, MeasurableSet[now₂ (id : Duo → Duo) u.val] S →
      Measurable[F u.val] (fun ω => κ ω S)) : Causal₂ F κ := by
  intro t S hs
  let J := fun u : ↥(cuts ∩ Iic t) => now₂ (id : Duo → Duo) u.val
  let c := fun u => {S | MeasurableSet[J u] S}
  have hp : IsPiSystem (⋃ u, c u) := by
    apply isPiSystem_iUnion_of_monotone c
    · exact fun u => @isPiSystem_measurableSet _ (J u)
    · intro u v huv A ha
      exact now₂_mono id (show u.val ≤ v.val from huv) A ha
  have hle : (⨆ u, J u) ≤ (inferInstance : MeasurableSpace Duo) :=
    iSup_le fun u => now₂_le measurable_id u.val
  refine kernel_pi (generateFrom_iUnion_measurableSet J).symm hp hle ?_ S (both_from_cuts id t _ hs)
  intro A ha
  obtain ⟨u,hu⟩ := mem_iUnion.mp ha
  exact (hb ⟨u.val,u.property.1⟩ A hu).mono (F.mono u.property.2) le_rfl

theorem causal_draw₂ [F.IsComplete P] {L : Ω → B} {Z : Ω → Duo}
    (hL : Measurable[F 0] L) (hz : Measurable Z) (hp : ∀ t, now₂ Z t ≤ F t) :
    ∀ᵐ b ∂P.map L, Causal₂ F (draw₂ N L Z b) := by
  letI : Countable ↥cuts := cuts_count.to_subtype
  have step (u : ↥cuts) :
      ∀ᵐ b ∂P.map L, ∀ S, MeasurableSet[now₂ (id : Duo → Duo) u.val] S →
        Measurable[F u.val] (fun ω => draw₂ N L Z b ω S) := by
    haveI : @CountablyGenerated Duo (now₂ id u.val) := by
      rw [both_eq]
      exact CountablyGenerated.comap (both u.val ∘ id)
    obtain ⟨a,pa,ea,ha⟩ := @count_pi Duo (now₂ id u.val) _
    have hle : now₂ (id : Duo → Duo) u.val ≤ (inferInstance : MeasurableSpace Duo) :=
      now₂_le measurable_id u.val
    have hz' : (now₂ (id : Duo → Duo) u.val).comap Z ≤ F u.val := by
      rw [both_eq,comap_comp]
      have h := hp u.val
      rw [both_eq] at h
      exact h
    have h (i : ℕ) := causal_one₂ N hL hz u.val (hle _ (ha i)) (hz' _ ⟨_,ha i,rfl⟩)
    filter_upwards [ae_all_iff.mpr h] with b hb
    refine kernel_pi ea.symm pa hle ?_
    rintro _ ⟨i,rfl⟩
    exact hb i
  exact (ae_all_iff.mpr step).mono fun _ h => causal_cuts₂ h

theorem section_past₂ (hk : Causal₂ F κ) (t : ℝ≥0) (A : Set (Ω × Duo))
    (ha : MeasurableSet[plain₂ F t] A) :
    Measurable[F t] (fun ω => κ ω (Prod.mk ω ⁻¹' A)) := by
  have hpast := plain₂_le F t
  unfold plain₂ at ha hpast
  rw [both_eq] at ha hpast
  refine sup_induction (G:=(F t).comap Prod.fst) (H:=MeasurableSpace.comap (both t ∘ Prod.snd) inferInstance)
    (C:=fun S => Measurable[F t] (fun ω => κ ω (Prod.mk ω ⁻¹' S)))
    ?_ ?_ ?_ ?_ A ha
  · simp
  · rintro _ _ ⟨D,hd,rfl⟩ ⟨U,hu,rfl⟩
    let B := both t ⁻¹' U
    have hm : Measurable[F t] (fun ω => κ ω B) := by
      apply hk t B
      rw [both_eq]
      exact ⟨U,hu,rfl⟩
    convert hm.indicator hd using 1
    funext ω
    symm
    by_cases hw : ω ∈ D
    · rw [indicator_of_mem hw]
      congr 1
      ext z
      simp [B,hw]
    rw [indicator_of_notMem hw,show Prod.mk ω ⁻¹' (Prod.fst ⁻¹' D ∩
      (both t ∘ Prod.snd) ⁻¹' U) = ∅ by ext z; simp [hw],measure_empty]
  · intro B hb ih
    have he (ω : Ω) : κ ω (Prod.mk ω ⁻¹' Bᶜ) =
        1 - κ ω (Prod.mk ω ⁻¹' B) := by
      rw [preimage_compl,measure_compl ((hpast B hb).preimage
        (show Measurable (Prod.mk ω : Duo → Ω × Duo) from measurable_const.prodMk measurable_id)) (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub ih
  intro f hd hf ih
  have he (ω : Ω) : κ ω (Prod.mk ω ⁻¹' ⋃ i, f i) =
      ∑' i, κ ω (Prod.mk ω ⁻¹' f i) := by
    rw [preimage_iUnion,measure_iUnion (fun i j hij => (hd hij).preimage _)
      (fun i => (hpast (f i) (hf i)).preimage (show Measurable (Prod.mk ω : Duo → Ω × Duo) from measurable_const.prodMk measurable_id))]
  simp_rw [he]
  let : MeasurableSpace Ω := F t
  exact Measurable.tsum ih

theorem factor_past₂ (hk : Causal₂ F κ) (t : ℝ≥0) {A : Set (Ω × Duo)}
    (hc : MeasurableSet[plain₂ F t] A)
    {D : Set Ω} (hd : MeasurableSet[futureCounts N.count t] D) :
    P.compProd κ (A ∩ Prod.fst ⁻¹' D) = P.compProd κ A * P D := by
  have ha := plain₂_le F t _ hc
  have hm := future_le N t _ hd
  have he (ω : Ω) : κ ω (Prod.mk ω ⁻¹' (A ∩ Prod.fst ⁻¹' D)) =
      D.indicator (fun ω => κ ω (Prod.mk ω ⁻¹' A)) ω := by
    by_cases h : ω ∈ D
    · rw [indicator_of_mem h]
      congr 1
      ext z
      simp [h]
    rw [indicator_of_notMem h,show Prod.mk ω ⁻¹' (A ∩ Prod.fst ⁻¹' D) = ∅ by ext z;simp [h],measure_empty]
  rw [Measure.compProd_apply (ha.inter (measurable_fst hm)),Measure.compProd_apply ha]
  simp_rw [he]
  rw [lintegral_indicator hm]
  exact cut_integral N hd (section_past₂ hk t _ hc)

theorem first_law₂ (P : Measure Ω) [IsProbabilityMeasure P]
    (κ : Kernel Ω Duo) [IsMarkovKernel κ] : (P.compProd κ).map Prod.fst = P :=
  Measure.fst_compProd P κ

theorem no_leak₂ (hk : Causal₂ F κ) (t : ℝ≥0) :
    Indep (combined₂ (P.compProd κ) F t)
      ((futureCounts N.count t).comap (outcome₂ (P.compProd κ))) (extended₂ (P.compProd κ)) := by
  rw [Indep_iff]
  rintro A _ ha ⟨D,hd,rfl⟩
  have hD := (preserves₂ (first_law₂ P κ)).measure_preimage (future_le N t _ hd).nullMeasurableSet
  rw [hD]
  exact factor_past₂ N hk t (A:=A) ha hd

def driver₂M (hk : Causal₂ F κ) :
    MarkedPRM α (extended₂ (P.compProd κ)) (joined₂ (P.compProd κ) F) :=
  pull_driver N (preserves₂ (first_law₂ P κ)) (embed_past₂ _ F)
    (right_future N (preserves₂ (first_law₂ P κ)) (no_leak₂ N hk))


end Lifting

end SHEUnified.Group11.Fibre.DF5

#check @SHEUnified.Group11.Fibre.DF5.Lifting.causal_cuts₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.causal_cuts₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.causal_draw₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.causal_draw₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.section_past₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.section_past₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.factor_past₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.factor_past₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.no_leak₂
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.no_leak₂
#check @SHEUnified.Group11.Fibre.DF5.Lifting.driver₂M
#print axioms SHEUnified.Group11.Fibre.DF5.Lifting.driver₂M
