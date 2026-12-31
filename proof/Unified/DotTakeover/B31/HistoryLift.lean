import Unified.DotTakeover.B31.HistoryCounts
import Actual.WhiteFuture

/-! The single-cut condition holds simultaneously for every cut and
every past event. The pullback therefore retains the actual marked
random measure on the completed right-continuous filtration. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild SheTheorem
  SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open scoped NNReal ENNReal Topology BoundedContinuousFunction CompactlySupported
noncomputable section
namespace SHEUnified.Group11.Fibre
open SHEClosed.Actual.Limit SHEClosed.Actual.PathSpace

open SHEClosed.Actual.Tight MeasurableSpace Unified.Stable
namespace Mark


variable {Ω B : Type*} [m : MeasurableSpace Ω] [MeasurableSpace B]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    {α : Index} (N : MarkedPRM α P F) {κ : Kernel Ω State} [IsMarkovKernel κ]

def Causal (F : Filtration ℝ≥0 m) (κ : Kernel Ω State) : Prop :=
  ∀ t S, MeasurableSet[now (id : State → State) t] S →
    Measurable[F t] (fun ω => κ ω S)

theorem kernel_pi {E : Type*} [mE : MeasurableSpace E] {κ : Kernel Ω E} [IsMarkovKernel κ]
    {G : MeasurableSpace E} {H : MeasurableSpace Ω}
    {c : Set (Set E)} (hc : G = generateFrom c) (hp : IsPiSystem c)
    (hle : G ≤ mE)
    (hb : ∀ S ∈ c, Measurable[H] (fun ω => κ ω S)) :
    ∀ S, MeasurableSet[G] S → Measurable[H] (fun ω => κ ω S) := by
  refine MeasurableSpace.induction_on_inter
    (C:=fun S _ => Measurable[H] (fun ω => κ ω S)) hc hp ?_ hb ?_ ?_
  · simp
  · intro S hs ih
    have he (ω : Ω) : κ ω Sᶜ = 1 - κ ω S := by
      rw [measure_compl (hle S hs) (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub ih
  intro f hd hf ih
  have he (ω : Ω) : κ ω (⋃ i, f i) = ∑' i, κ ω (f i) :=
    measure_iUnion hd fun i => hle _ (hf i)
  simp_rw [he]
  let : MeasurableSpace Ω := H
  exact Measurable.tsum ih

theorem causal_cuts
    (hb : ∀ u : ↥cuts, ∀ S, MeasurableSet[now (id : State → State) u.val] S →
      Measurable[F u.val] (fun ω => κ ω S)) : Causal F κ := by
  intro t S hs
  let J := fun u : ↥(cuts ∩ Iic t) => now (id : State → State) u.val
  let c := fun u => {S | MeasurableSet[J u] S}
  have hp : IsPiSystem (⋃ u, c u) := by
    apply isPiSystem_iUnion_of_monotone c
    · exact fun u => @isPiSystem_measurableSet _ (J u)
    · intro u v huv A ha
      exact now_mono id (show u.val ≤ v.val from huv) A ha
  have hle : (⨆ u, J u) ≤ (inferInstance : MeasurableSpace State) :=
    iSup_le fun u => (before_cont u.val).measurable.comap_le
  refine kernel_pi (generateFrom_iUnion_measurableSet J).symm hp hle ?_ S (now_from_cuts t _ hs)
  intro A ha
  obtain ⟨u,hu⟩ := mem_iUnion.mp ha
  exact (hb ⟨u.val,u.property.1⟩ A hu).mono (F.mono u.property.2) le_rfl

theorem causal_draw [F.IsComplete P] {L : Ω → B} {Z : Ω → State}
    (hL : Measurable[F 0] L) (hz : Measurable Z) (hp : ∀ t, now Z t ≤ F t) :
    ∀ᵐ b ∂P.map L, Causal F (draw N L Z b) := by
  letI : Countable ↥cuts := cuts_count.to_subtype
  have step (u : ↥cuts) :
      ∀ᵐ b ∂P.map L, ∀ S, MeasurableSet[now (id : State → State) u.val] S →
        Measurable[F u.val] (fun ω => draw N L Z b ω S) := by
    haveI : @CountablyGenerated State (now id u.val) := CountablyGenerated.comap (before u.val)
    obtain ⟨a,pa,ea,ha⟩ := @count_pi State (now id u.val) _
    have hle : now (id : State → State) u.val ≤ (inferInstance : MeasurableSpace State) :=
      (before_cont u.val).measurable.comap_le
    have hz' : (now (id : State → State) u.val).comap Z ≤ F u.val := by
      unfold now
      rw [comap_comp]
      exact hp _
    have h (i : ℕ) := causal_one N hL hz u.val (hle _ (ha i)) (hz' _ ⟨_,ha i,rfl⟩)
    filter_upwards [ae_all_iff.mpr h] with b hb
    refine kernel_pi ea.symm pa hle ?_
    rintro _ ⟨i,rfl⟩
    exact hb i
  exact (ae_all_iff.mpr step).mono fun _ h => causal_cuts h

theorem section_past (hk : Causal F κ) (t : ℝ≥0) (A : Set (Ω × State))
    (ha : MeasurableSet[plain F t] A) :
    Measurable[F t] (fun ω => κ ω (Prod.mk ω ⁻¹' A)) := by
  refine sup_induction (G:=(F t).comap Prod.fst) (H:=now Prod.snd t)
    (C:=fun S => Measurable[F t] (fun ω => κ ω (Prod.mk ω ⁻¹' S)))
    ?_ ?_ ?_ ?_ A ha
  · simp
  · rintro _ _ ⟨D,hd,rfl⟩ ⟨U,hu,rfl⟩
    let B := before t ⁻¹' U
    have hm : Measurable[F t] (fun ω => κ ω B) := hk t B ⟨U,hu,rfl⟩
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
    have he (ω : Ω) : κ ω (Prod.mk ω ⁻¹' Bᶜ) =
        1 - κ ω (Prod.mk ω ⁻¹' B) := by
      rw [preimage_compl,measure_compl ((plain_le F t B hb).preimage
        (show Measurable (Prod.mk ω : State → Ω × State) from measurable_const.prodMk measurable_id)) (measure_ne_top _ _),measure_univ]
    simp_rw [he]
    exact measurable_const.sub ih
  intro f hd hf ih
  have he (ω : Ω) : κ ω (Prod.mk ω ⁻¹' ⋃ i, f i) =
      ∑' i, κ ω (Prod.mk ω ⁻¹' f i) := by
    rw [preimage_iUnion,measure_iUnion (fun i j hij => (hd hij).preimage _)
      (fun i => (plain_le F t (f i) (hf i)).preimage (show Measurable (Prod.mk ω : State → Ω × State) from measurable_const.prodMk measurable_id))]
  simp_rw [he]
  let : MeasurableSpace Ω := F t
  exact Measurable.tsum ih

theorem cut_integral {t : ℝ≥0} {D : Set Ω} (hd : MeasurableSet[futureCounts N.count t] D)
    {g : Ω → ℝ≥0∞} (hg : Measurable[F t] g) :
    (∫⁻ ω in D, g ω ∂P) = (∫⁻ ω, g ω ∂P) * P D := by
  have hm := hg.mono (F.le _) le_rfl
  have he := old_factor (F.le t) (N.future t) MeasurableSet.univ hd hg
  rw [univ_inter,Measure.restrict_univ] at he
  have he' := congrArg (fun M : Measure ℝ≥0∞ => ∫⁻ y, y ∂M) he
  change (∫⁻ y, y ∂(P.restrict D).map g) = ∫⁻ y, y ∂(P D • P.map g) at he'
  rw [lintegral_smul_measure,lintegral_map measurable_id' hm,
    lintegral_map measurable_id' hm,smul_eq_mul,mul_comm] at he'
  exact he'

theorem factor_past (hk : Causal F κ) (t : ℝ≥0) {A : Set (Ω × State)}
    (hc : MeasurableSet[plain F t] A)
    {D : Set Ω} (hd : MeasurableSet[futureCounts N.count t] D) :
    P.compProd κ (A ∩ Prod.fst ⁻¹' D) = P.compProd κ A * P D := by
  have ha := plain_le F t _ hc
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
  exact cut_integral N hd (section_past hk t _ hc)

theorem first_law (P : Measure Ω) [IsProbabilityMeasure P]
    (κ : Kernel Ω State) [IsMarkovKernel κ] : (P.compProd κ).map Prod.fst = P :=
  Measure.fst_compProd P κ

theorem no_leak (hk : Causal F κ) (t : ℝ≥0) :
    Indep (combined (P.compProd κ) F t)
      ((futureCounts N.count t).comap (outcome (P.compProd κ))) (extended (P.compProd κ)) := by
  rw [Indep_iff]
  rintro A _ ha ⟨D,hd,rfl⟩
  have hD := (preserves (first_law P κ)).measure_preimage (future_le N t _ hd).nullMeasurableSet
  rw [hD]
  exact factor_past N hk t (A:=A) ha hd

def driver (hk : Causal F κ) :
    MarkedPRM α (extended (P.compProd κ)) (joined (P.compProd κ) F) :=
  pull_driver N (preserves (first_law P κ)) (embed_past _ F)
    (right_future N (preserves (first_law P κ)) (no_leak N hk))

end Mark
end SHEUnified.Group11.Fibre
