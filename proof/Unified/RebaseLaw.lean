import Unified.RebaseDelay

/-! A separate law-identification implication. Only an unconditional
one-time marginal formula for random finite starts is supplied to these
theorems. The two dynamics and their tilted restarts supply all the other
inputs, including the stopped filtration and past-event tests. -/
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Shift
open Stable
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    {γ : ℝ} {b : Index} {W : WhiteNoise P F} {N : MarkedPRM b P F}
    {ξ η : Ω → FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {B : Set Ω} {S : Type*} [MeasurableSpace S] {Z : Ω → S}

variable {t : ℝ≥0} {K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)} [IsMarkovKernel K]

def WhiteMarginal (Ω : Type*) [m : MeasurableSpace Ω] (γ : ℝ) (t : ℝ≥0)
    (K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)) : Prop :=
  ∀ {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω},
    WhiteStart W γ ξ X u → P.map (X t) = (P.map ξ).bind K

def JumpMarginal (Ω : Type*) [m : MeasurableSpace Ω] (b : Index) (γ : ℝ) (t : ℝ≥0)
    (K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)) : Prop :=
  ∀ {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous] {N : MarkedPRM b P F}
    {ξ : Ω → FiniteMeasure ℝ} {X : Paths.Process Ω} {u : Paths.Field Ω},
    JumpStart N γ ξ X u → P.map (X t) = (P.map ξ).bind K

def Transition (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (t : ℝ≥0)
    (K : Kernel (FiniteMeasure ℝ) (FiniteMeasure ℝ)) : Prop :=
  ∀ {τ : Ω → ℝ≥0} (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))),
    ∀ B : Set Ω, MeasurableSet[hτ.measurableSpace] B →
      (P.restrict B).map (path τ X t) = ((P.restrict B).map (state τ X)).bind K

theorem WhiteStart.transition (h : WhiteStart W γ ξ X u) (hk : WhiteMarginal Ω γ t K) :
    Transition P F X t K := by
  intro τ hτ B hB
  have hr := h.restart hτ
  have hy := (hr.1.paths.adapted t).mono ((filtration hτ).le _) le_rfl
  have hx := (read_stopping hτ h.1.paths.adapted h.1.paths.cadlag).mono hτ.measurableSpace_le le_rfl
  exact reweight_kernel hy hx K (hk hr) (hk (h.rebase_restart hτ hB))

theorem JumpStart.transition (h : JumpStart N γ ξ X u) (hk : JumpMarginal Ω b γ t K) :
    Transition P F X t K := by
  intro τ hτ B hB
  have hr := h.restart hτ
  have hy := (hr.1.paths.adapted t).mono ((filtration hτ).le _) le_rfl
  have hx := (read_stopping hτ h.1.paths.adapted h.1.paths.cadlag).mono hτ.measurableSpace_le le_rfl
  exact reweight_kernel hy hx K (hk hr) (hk (h.rebase_restart hτ hB))

omit [F.IsRightContinuous] [IsMarkovKernel K] in
theorem Transition.event (h : Transition P F X t K) (hp : RandomPaths P F γ ξ X u)
    (hB : MeasurableSet[hτ.measurableSpace] B)
    {A : Set (FiniteMeasure ℝ)} (ha : MeasurableSet A) :
    P (B ∩ path τ X t ⁻¹' A) = ∫⁻ ω in B, K (state τ X ω) A ∂P := by
  have hx := (read_stopping hτ hp.adapted hp.cadlag).mono hτ.measurableSpace_le le_rfl
  have hy := ((hp.restart hτ).adapted t).mono ((filtration hτ).le _) le_rfl
  rw [inter_comm,← Measure.restrict_apply (hy ha),← Measure.map_apply hy ha,
    h hτ B hB,Measure.bind_apply ha K.measurable.aemeasurable,lintegral_map (K.measurable_coe ha) hx]

omit [F.IsRightContinuous] in
theorem Transition.joint (h : Transition P F X t K) (hp : RandomPaths P F γ ξ X u)
    (hz : Measurable[hτ.measurableSpace] Z) {f : S → FiniteMeasure ℝ}
    (hf : Measurable f) (he : state τ X =ᵐ[P] (f ∘ Z)) :
    P.map (fun ω => (Z ω,path τ X t ω)) = P.map Z ⊗ₘ K.comap f hf := by
  have hy := ((hp.restart hτ).adapted t).mono ((filtration hτ).le _) le_rfl
  have hm := hz.mono hτ.measurableSpace_le le_rfl
  apply Measure.ext_prod
  intro A B hA hB
  rw [Measure.map_apply (hm.prodMk hy) (hA.prod hB),Measure.compProd_apply_prod hA hB,
    setLIntegral_map hA ((K.comap f hf).measurable_coe hB) hm,mk_preimage_prod,
    h.event hτ hp (hz hA) hB]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with ω hw
  rw [hw]
  rfl

/-- Uniqueness of the actual kernel when identified by all past events.
The input kernel is a kernel on the conditioning σ-algebra. -/
theorem identify_stateLaw {Ω : Type*} {g : MeasurableSpace Ω} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] (hg : g ≤ m)
    {Y : Ω → FiniteMeasure ℝ} (hy : Measurable Y) (hr : ∀ᵐ ω ∂P, Y ω ∈ regularMeasures)
    (J : @Kernel Ω (FiniteMeasure ℝ) g _) [IsMarkovKernel J]
    (hj : ∀ B : Set Ω, MeasurableSet[g] B →
      (P.restrict B).map Y = (P.restrict B).bind J) :
    ∀ᵐ ω ∂P, stateLaw g P Y ω = J ω := by
  have hx : Measurable[m,g] (id : Ω → Ω) := fun _ hs => hg _ hs
  have hm := J.measurable.mono hg le_rfl
  have ht := hj univ MeasurableSet.univ
  rw [Measure.restrict_univ] at ht
  have hs : ∀ᵐ ω ∂P, ∀ᵐ ν ∂J ω, ν ∈ regularMeasures := by
    apply Measure.ae_ae_of_ae_bind hm.aemeasurable
    rw [← ht]
    exact (ae_map_iff hy.aemeasurable measurable_regularMeasures).mpr hr
  have hu : (@Measure.map Ω Ω m g id P) ⊗ₘ J =
      @Measure.map Ω (Ω × FiniteMeasure ℝ) m (@MeasurableSpace.prod _ _ g _)
        (fun ω => (id ω,Y ω)) P := by
    apply Measure.ext_prod
    intro B A hB hA
    rw [Measure.compProd_apply_prod hB hA,@setLIntegral_map Ω Ω m g _ _ _ _ hB (J.measurable_coe hA) hx,
      Measure.map_apply (hx.prodMk hy) (hB.prod hA),mk_preimage_prod]
    have he := congrArg (fun μ : Measure (FiniteMeasure ℝ) => μ A) (hj B hB)
    simp only [Measure.map_apply hy hA,Measure.bind_apply hA hm.aemeasurable,
      Measure.restrict_apply (hy hA),inter_comm _ B] at he
    exact he.symm
  have hv := measurable_recover.comp hy
  have := Kernel.IsMarkovKernel.map J measurable_recover
  have he := condDistrib_ae_eq_of_measure_eq_compProd_of_measurable (μ:=P) hx hv
    (κ:=J.map recoveredProfile) (by
      rw [Measure.compProd_map measurable_recover,hu,Measure.map_map
        ((@measurable_id Ω g).prodMap measurable_recover) (hx.prodMk hy)]
      rfl)
  have he' := @ae_of_ae_map Ω Ω m g P id (@Measurable.aemeasurable Ω Ω m g id P hx)
    (fun ω => @condDistrib Ω Ω C(ℝ,ℝ≥0) _ _ _ m g (recoveredProfile ∘ Y) id P _ ω =
      (J.map recoveredProfile) ω) he
  filter_upwards [hs,he'] with ω hw heq
  change @condDistrib Ω Ω C(ℝ,ℝ≥0) _ _ _ m g (recoveredProfile ∘ Y) id P _ ω =
    (J.map recoveredProfile) ω at heq
  rw [stateLaw,Kernel.map_apply _ measurable_assemble,heq,Kernel.map_apply _ measurable_recover,
    Measure.map_map measurable_assemble measurable_recover]
  exact (Measure.map_congr (hw.mono fun _ hh => assemble_recover hh)).trans Measure.map_id
omit [F.IsRightContinuous] in
theorem Transition.identify (h : Transition P F X t K) (hp : RandomPaths P F γ ξ X u)
    (hf : Fixed (path τ X) P) (ht : 0 < t) :
    ∀ᵐ ω ∂P, delayLaw X t P hτ ω = K (state τ X ω) := by
  have hr := hp.restart hτ
  have hx : Measurable[hτ.measurableSpace] (state τ X) :=
    read_stopping hτ hp.adapted hp.cadlag
  have hy := (hr.adapted t).mono ((filtration hτ).le _) le_rfl
  have hs : ∀ᵐ ω ∂P, path τ X t ω ∈ regularMeasures :=
    ((hf.reading hr.adapted ht).2).mono fun ω he =>
      ⟨recoveredProfile _,(recoveredProfile _).continuous,he⟩
  refine identify_stateLaw hτ.measurableSpace_le hy hs (K.comap _ hx) ?_
  intro A hA
  rw [h hτ A hA,Measure.bind_map (hx.mono hτ.measurableSpace_le le_rfl).aemeasurable
    K.measurable.aemeasurable]
  rfl

theorem WhiteStart.identify_delay (h : WhiteStart W γ ξ X u) (ht : 0 < t)
    (hk : WhiteMarginal Ω γ t K) :
    ∀ᵐ ω ∂P, delayLaw X t P hτ ω = K (state τ X ω) :=
  Transition.identify hτ (h.transition hk) h.1.paths (h.restart hτ).2 ht

theorem JumpStart.identify_delay (h : JumpStart N γ ξ X u) (ht : 0 < t)
    (hk : JumpMarginal Ω b γ t K) :
    ∀ᵐ ω ∂P, delayLaw X t P hτ ω = K (state τ X ω) :=
  Transition.identify hτ (h.transition hk) h.1.paths (h.restart hτ).2 ht

end Unified.Shift
