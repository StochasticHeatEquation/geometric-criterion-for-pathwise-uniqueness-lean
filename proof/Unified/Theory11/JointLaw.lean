import Unified.Theory11.AlmostFinite
import Unified.RebaseRestart
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-! Conditional pair law on the coordinate sigma algebra. Both coordinates
read the same random measure, even after restriction to a past event. -/
noncomputable section
open Set Filter MeasureTheory TopologicalSpace ProbabilityTheory Unified.Stable Unified.Shift
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {a b : Ω → State D} {τ σ : Ω → WithTop ℝ≥0} {B : Set Ω}

abbrev Starts (D : Finset ℤ) := State D × State D
abbrev Tracks (D : Finset ℤ) := Path D × Path D

def shared (P : Model D) (α : Index) (z : Starts D × Measure Point) : Tracks D :=
  (flowMap P α (z.1.1,z.2),flowMap P α (z.1.2,z.2))

theorem shared_meas (P : Model D) (α : Index) : Measurable (shared P α) :=
  ((flowMap_measurable P α).comp (measurable_fst.fst.prodMk measurable_snd)).prodMk
    ((flowMap_measurable P α).comp (measurable_fst.snd.prodMk measurable_snd))

theorem noise_meas (N : MarkedPRM α μ F) : Measurable N.N :=
  Measure.measurable_of_measurable_coe _ N.eval

theorem shared_fixed (P : Model D) (α : Index) (z : Starts D) :
    Measurable (fun ν => shared P α (z,ν)) :=
  (shared_meas P α).comp measurable_prodMk_left

def jointKernel (P : Model D) (N : MarkedPRM α μ F) : Kernel (Starts D) (Tracks D) where
  toFun z := (μ.map N.N).map (fun ν => shared P α (z,ν))
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have he (z : Starts D) := Measure.map_apply (μ := μ.map N.N) (shared_fixed P α z) hA
    simp_rw [he]
    exact measurable_measure_prodMk_left ((shared_meas P α) hA)

theorem jointKernel_markov (P : Model D) (N : MarkedPRM α μ F) :
    IsMarkovKernel (jointKernel P N) := by
  exact ⟨fun z => show IsProbabilityMeasure ((μ.map N.N).map (fun ν => shared P α (z,ν))) from inferInstance⟩

attribute [instance] jointKernel_markov

theorem jointKernel_event (P : Model D) (N : MarkedPRM α μ F)
    {A : Set (Tracks D)} (hA : MeasurableSet A) :
    Measurable (fun z => jointKernel P N z A) :=
  (jointKernel P N).measurable_coe hA

theorem jointKernel_bind (P : Model D) (N : MarkedPRM α μ F) (ρ : Measure (Starts D)) :
    (ρ.prod (μ.map N.N)).map (shared P α) = ρ.bind (jointKernel P N) := by
  ext A hA
  rw [Measure.map_apply (shared_meas P α) hA,Measure.prod_apply ((shared_meas P α) hA),
    Measure.bind_apply hA (jointKernel P N).measurable.aemeasurable]
  exact lintegral_congr fun z => (Measure.map_apply (μ := μ.map N.N) (shared_fixed P α z) hA).symm

variable [F.IsComplete μ] [F.IsRightContinuous] {Z : Ω → Starts D}

/-- The shift cuts out time zero. State observations at the cut retain the jump there. -/
def jointFuture (P : Model D) (N : MarkedPRM α μ F) (τ : Ω → WithTop ℝ≥0)
    (Z : Ω → Starts D) (ω : Ω) :=
  shared P α (Z ω,shiftedMeasure N (finiteVersion τ ω) ω)

theorem jointFuture_meas (P : Model D) (N : MarkedPRM α μ F)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hz : Measurable[hτ.measurableSpace] Z) : Measurable (jointFuture P N τ Z) :=
  (shared_meas P α).comp ((hz.mono hτ.measurableSpace_le le_rfl).prodMk
    (noise_meas (randomPRM N (finiteVersion_stop hτ hf))))

theorem jointFuture_law (P : Model D) (N : MarkedPRM α μ F)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hz : Measurable[hτ.measurableSpace] Z) :
    μ.map (jointFuture P N τ Z) = (μ.map Z).bind (jointKernel P N) := by
  rw [finiteVersion_space hτ hf] at hz
  rw [← jointKernel_bind,← prm_joint_past (finiteVersion_stop hτ hf) N hz]
  exact (Measure.map_map (shared_meas P α) ((hz.mono (finiteVersion_stop hτ hf).measurableSpace_le
    le_rfl).prodMk (noise_meas (randomPRM N (finiteVersion_stop hτ hf))))).symm

theorem jointFuture_cond (P : Model D) (N : MarkedPRM α μ F)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hz : Measurable[hτ.measurableSpace] Z) (hB : MeasurableSet[hτ.measurableSpace] B) :
    μ[|B].map (jointFuture P N τ Z) = (μ[|B].map Z).bind (jointKernel P N) := by
  rw [finiteVersion_space hτ hf] at hz hB
  rw [← jointKernel_bind,← jump_cond_joint (finiteVersion_stop hτ hf) N hB hz]
  exact (Measure.map_map (shared_meas P α) ((hz.mono (finiteVersion_stop hτ hf).measurableSpace_le
    le_rfl).prodMk (noise_meas (randomPRM N (finiteVersion_stop hτ hf))))).symm

theorem jointFuture_restrict (P : Model D) (N : MarkedPRM α μ F)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hz : Measurable[hτ.measurableSpace] Z) (hB : MeasurableSet[hτ.measurableSpace] B) :
    (μ.restrict B).map (jointFuture P N τ Z) =
      ((μ.restrict B).map Z).bind (jointKernel P N) := by
  have h : μ.restrict B = μ B • μ[|B] := by
    by_cases hn : μ B = 0
    · rw [Measure.restrict_eq_zero.mpr hn,hn,zero_smul]
    rw [ProbabilityTheory.cond,smul_smul,ENNReal.mul_inv_cancel hn (measure_ne_top μ B),one_smul]
  rw [h,Measure.map_smul _ (jointFuture_meas P N hτ hf hz).aemeasurable,
    Measure.map_smul _ (hz.mono hτ.measurableSpace_le le_rfl).aemeasurable,
    Measure.bind_smul _ _ (jointKernel P N).measurable.aemeasurable,
    jointFuture_cond P N hτ hf hz hB]

/-- Bounded real tests require no countable generation of the target. -/
theorem test_bind {S E : Type*} [MeasurableSpace S] [MeasurableSpace E]
    {Z : Ω → S} {V : Ω → E} {K : Kernel S E} [IsMarkovKernel K]
    (hz : Measurable Z) (hv : Measurable V)
    (he : (μ.restrict B).map V = ((μ.restrict B).map Z).bind K)
    {g : E → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ x, ‖g x‖ ≤ C) :
    (∫ ω in B, g (V ω) ∂μ) = ∫ ω in B, ∫ y, g y ∂K (Z ω) ∂μ := by
  let L := Kernel.const Unit ((μ.restrict B).map Z)
  have h : (μ.restrict B).map V = (K ∘ₖ L) () := by
    exact he.trans (Kernel.comp_apply K L ()).symm
  have hi : Integrable g ((K ∘ₖ L) ()) := by
    rw [← h]
    exact Integrable.of_bound hg.aestronglyMeasurable C (ae_of_all _ hb)
  have hm := hg.stronglyMeasurable.integral_kernel (κ := K)
  rw [← integral_map hv.aemeasurable hg.aestronglyMeasurable,h,Kernel.integral_comp hi]
  exact integral_map hz.aemeasurable hm.aestronglyMeasurable

theorem jointFuture_test (P : Model D) (N : MarkedPRM α μ F)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (hz : Measurable[hτ.measurableSpace] Z) (hB : MeasurableSet[hτ.measurableSpace] B)
    {g : Tracks D → ℝ} (hg : Measurable g) {C : ℝ} (hb : ∀ z, ‖g z‖ ≤ C) :
    (∫ ω in B, g (jointFuture P N τ Z ω) ∂μ) =
      ∫ ω in B, ∫ y, g y ∂jointKernel P N (Z ω) ∂μ :=
  test_bind (hz.mono hτ.measurableSpace_le le_rfl) (jointFuture_meas P N hτ hf hz)
    (jointFuture_restrict P N hτ hf hz hB) hg hb

/-! Regular tracks use the trace of the coordinate sigma algebra. We construct
the lift using actual paths without assuming measurability of the ambient subset. -/
abbrev RegularTracks (D : Finset ℤ) :=
  {x : Tracks D // IsCadlag x.1 ∧ IsCadlag x.2}

def denseOrder (D : Finset ℤ) : Set (Tracks D) :=
  {x | ∀ n : ℕ, ∀ i : ↥D, x.1 (denseSeq ℝ≥0 n) i ≤ x.2 (denseSeq ℝ≥0 n) i}

theorem denseOrder_meas (D : Finset ℤ) : MeasurableSet (denseOrder D) := by
  simp only [denseOrder,ofPred_forall]
  refine MeasurableSet.iInter fun n => MeasurableSet.iInter fun i => ?_
  exact measurableSet_le (by fun_prop) (by fun_prop)

theorem denseOrder_iff (x : RegularTracks D) :
    x.val ∈ denseOrder D ↔ ∀ t, x.val.1 t ≤ x.val.2 t := by
  refine ⟨fun h t i => ?_,fun h n i => h _ i⟩
  by_contra! hn
  have ev : Continuous (fun a : State D => a i) := continuous_apply i
  have h1 := (ev.tendsto _).comp (x.property.1.isRightContinuous t).tendsto
  have h2 := (ev.tendsto _).comp (x.property.2.isRightContinuous t).tendsto
  have he : ∀ᶠ u in 𝓝[>] t, x.val.2 u i < x.val.1 u i :=
    h2.eventually_lt h1 hn
  obtain ⟨r,hr,he'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨_,⟨n,rfl⟩,hu,hv⟩ := (denseRange_denseSeq ℝ≥0).exists_between (show t < r from hr)
  exact (h n i).not_gt (he' ⟨hu,hv⟩)

theorem regularOrder_meas (D : Finset ℤ) :
    MeasurableSet {x : RegularTracks D | ∀ t, x.val.1 t ≤ x.val.2 t} := by
  have he : {x : RegularTracks D | ∀ t, x.val.1 t ≤ x.val.2 t} =
      Subtype.val ⁻¹' denseOrder D := Set.ext fun x => (denseOrder_iff x).symm
  rw [he]
  exact measurable_subtypeVal (denseOrder_meas D)

def pairShift (τ : Ω → WithTop ℝ≥0) (X Y : Ω → Path D) (ω : Ω) : Tracks D :=
  (relative (finiteVersion τ) X ω,relative (finiteVersion τ) Y ω)

def regularShift (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (ω : Ω) : RegularTracks D :=
  ⟨pairShift τ X Y ω,translate_cadlag (hx.paths ω) _,translate_cadlag (hy.paths ω) _⟩

omit [F.IsRightContinuous] in
theorem pairShift_meas (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    Measurable (pairShift τ X Y) := by
  have hm {V : Ω → Path D} {c : Ω → State D} (h : Beyond P N τ c V) :
      Measurable (relative (finiteVersion τ) V) := by
    apply measurable_pi_iff.mpr
    intro u
    have hs := stopping (finiteVersion_stop hτ hf) u
    exact (sample_vector hs h.adapted h.paths).mono hs.measurableSpace_le le_rfl
  exact (hm hx).prodMk (hm hy)

theorem pairShift_eq (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) :
    pairShift τ X Y =ᵐ[μ] jointFuture P N τ (fun ω => (a ω,b ω)) := by
  filter_upwards [hx.reader hτ hf,hy.reader hτ hf,finiteVersion_ae hf] with ω hu hv he
  exact Prod.ext (funext (hu _ he.symm)) (funext (hv _ he.symm))

theorem pairShift_test (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (ha : Measurable[hτ.measurableSpace] a) (hb : Measurable[hτ.measurableSpace] b)
    (hB : MeasurableSet[hτ.measurableSpace] B)
    {g : Tracks D → ℝ} (hg : Measurable g) {C : ℝ} (hc : ∀ z, ‖g z‖ ≤ C) :
    (∫ ω in B, g (pairShift τ X Y ω) ∂μ) =
      ∫ ω in B, ∫ y, g y ∂jointKernel P N (a ω,b ω) ∂μ := by
  refine Eq.trans ?_ (jointFuture_test P N hτ hf (ha.prodMk hb) hB hg hc)
  exact integral_congr_ae ((ae_restrict_of_ae (pairShift_eq hx hy hτ hf)).mono
    fun _ h => congrArg g h)

theorem lift_exists (P : Model D) (N : MarkedPRM α μ F) (z : Starts D) :
    ∃ ρ : Measure (RegularTracks D), ρ.map Subtype.val = jointKernel P N z ∧
      (z.1 ≤ z.2 → ∀ᵐ y ∂ρ, ∀ t, y.val.1 t ≤ y.val.2 t) := by
  let r : Ω → WithTop ℝ≥0 := fun _ => ↑(0 : ℝ≥0)
  have hr : IsStoppingTime F r := isStoppingTime_const F 0
  have hf : ∀ᵐ ω ∂μ, r ω ≠ ⊤ := ae_of_all μ fun _ => WithTop.coe_ne_top
  obtain ⟨X,hx,_⟩ := strong_continuation_ae hr hf N P (measurable_const (a := z.1))
  obtain ⟨Y,hy,_⟩ := strong_continuation_ae hr hf N P (measurable_const (a := z.2))
  have hm : Measurable (regularShift hx hy) := (pairShift_meas hx hy hr hf).subtype_mk
  refine ⟨μ.map (regularShift hx hy),?_,?_⟩
  · rw [Measure.map_map measurable_subtypeVal hm]
    change μ.map (pairShift r X Y) = _
    rw [Measure.map_congr (pairShift_eq hx hy hr hf),
      jointFuture_law P N hr hf (measurable_const (a := (z.1,z.2))),
      Measure.map_const,measure_univ,one_smul,Measure.dirac_bind (jointKernel P N).measurable]
  · intro ho
    apply (ae_map_iff hm.aemeasurable (regularOrder_meas D)).mpr
    filter_upwards [hx.order hy hr hf] with ω hw t
    exact (hw ho (finiteVersion r ω + t) bot_le).1

/-- The measurable structure on regular tracks is the trace of the coordinate
sigma algebra. Each measurable set is therefore tested via a coordinate event. -/
def regularKernel (P : Model D) (N : MarkedPRM α μ F) :
    Kernel (Starts D) (RegularTracks D) where
  toFun z := (lift_exists P N z).choose
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    obtain ⟨E,hE,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
    have he (z : Starts D) : (lift_exists P N z).choose (Subtype.val ⁻¹' E) =
        jointKernel P N z E := by
      rw [← Measure.map_apply measurable_subtypeVal hE,(lift_exists P N z).choose_spec.1]
    simp_rw [he]
    exact jointKernel_event P N hE

theorem regularKernel_map (P : Model D) (N : MarkedPRM α μ F) (z : Starts D) :
    (regularKernel P N z).map Subtype.val = jointKernel P N z :=
  (lift_exists P N z).choose_spec.1

theorem regularKernel_markov (P : Model D) (N : MarkedPRM α μ F) :
    IsMarkovKernel (regularKernel P N) := by
  constructor
  intro z
  apply (Measure.isProbabilityMeasure_map_iff (f := fun x : RegularTracks D => x.val)
    measurable_subtypeVal.aemeasurable).mp
  rw [regularKernel_map]
  infer_instance

attribute [instance] regularKernel_markov

theorem regularKernel_order (P : Model D) (N : MarkedPRM α μ F) {z : Starts D}
    (ho : z.1 ≤ z.2) :
    ∀ᵐ y ∂regularKernel P N z, ∀ t, y.val.1 t ≤ y.val.2 t :=
  (lift_exists P N z).choose_spec.2 ho

theorem jointKernel_dense (P : Model D) (N : MarkedPRM α μ F) {z : Starts D}
    (ho : z.1 ≤ z.2) : ∀ᵐ y ∂jointKernel P N z, y ∈ denseOrder D := by
  rw [← regularKernel_map]
  apply (ae_map_iff measurable_subtypeVal.aemeasurable (denseOrder_meas D)).mpr
  filter_upwards [regularKernel_order P N ho] with x hx using (denseOrder_iff x).mpr hx

theorem regularShift_law (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (ha : Measurable[hτ.measurableSpace] a) (hb : Measurable[hτ.measurableSpace] b)
    (hB : MeasurableSet[hτ.measurableSpace] B) :
    (μ.restrict B).map (regularShift hx hy) =
      ((μ.restrict B).map (fun ω => (a ω,b ω))).bind (regularKernel P N) := by
  have hm : Measurable (regularShift hx hy) := (pairShift_meas hx hy hτ hf).subtype_mk
  have he : ((μ.restrict B).map (regularShift hx hy)).map Subtype.val =
      (((μ.restrict B).map (fun ω => (a ω,b ω))).bind (regularKernel P N)).map Subtype.val := by
    rw [Measure.map_map measurable_subtypeVal hm,
      Measure.map_bind (regularKernel P N).measurable.aemeasurable measurable_subtypeVal.aemeasurable]
    simp_rw [regularKernel_map]
    exact (Measure.map_congr (ae_restrict_of_ae (pairShift_eq hx hy hτ hf))).trans
      (jointFuture_restrict P N hτ hf (ha.prodMk hb) hB)
  ext A hA
  obtain ⟨E,hE,rfl⟩ := MeasurableSpace.measurableSet_comap.mp hA
  rw [← Measure.map_apply measurable_subtypeVal hE,he,Measure.map_apply measurable_subtypeVal hE]

theorem regularShift_test (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (hτ : IsStoppingTime F τ) (hf : ∀ᵐ ω ∂μ, τ ω ≠ ⊤)
    (ha : Measurable[hτ.measurableSpace] a) (hb : Measurable[hτ.measurableSpace] b)
    (hB : MeasurableSet[hτ.measurableSpace] B)
    {g : RegularTracks D → ℝ} (hg : Measurable g) {C : ℝ} (hc : ∀ z, ‖g z‖ ≤ C) :
    (∫ ω in B, g (regularShift hx hy ω) ∂μ) =
      ∫ ω in B, ∫ y, g y ∂regularKernel P N (a ω,b ω) ∂μ :=
  test_bind ((ha.prodMk hb).mono hτ.measurableSpace_le le_rfl)
    (show Measurable (regularShift hx hy) from (pairShift_meas hx hy hτ hf).subtype_mk)
    (regularShift_law hx hy hτ hf ha hb hB) hg hc

/-- A later cut uses the observed (post-jump) pair. Only a.s. ordering of
the stops is needed, including when the two clocks agree. -/
theorem restart_pair_test (hx : Beyond P N τ a X) (hy : Beyond P N τ b Y)
    (hσ : IsStoppingTime F σ) (hf : ∀ᵐ ω ∂μ, σ ω ≠ ⊤) (hle : ∀ᵐ ω ∂μ, τ ω ≤ σ ω)
    (hB : MeasurableSet[hσ.measurableSpace] B)
    {g : RegularTracks D → ℝ} (hg : Measurable g) {C : ℝ} (hc : ∀ z, ‖g z‖ ≤ C) :
    (∫ ω in B, g (regularShift (hx.restrict hle) (hy.restrict hle) ω) ∂μ) =
      ∫ ω in B, ∫ y, g y ∂regularKernel P N
        (X ω (finiteVersion σ ω),Y ω (finiteVersion σ ω)) ∂μ :=
  regularShift_test (hx.restrict hle) (hy.restrict hle) hσ hf
    (hx.sample_meas hσ hf) (hy.sample_meas hσ hf) hB hg hc


omit [F.IsComplete μ] [F.IsRightContinuous] in
/-- The common-input kernel and its bounded-test readings are functions of
the initial pair. Measurability of the integral itself needs no bound. -/
theorem jointKernel_read {g : Tracks D → ℝ} (hg : Measurable g)
    (P : Model D) (N : MarkedPRM α μ F) :
    Measurable (fun z => ∫ y, g y ∂jointKernel P N z) :=
  (hg.stronglyMeasurable.integral_kernel (κ := jointKernel P N)).measurable

theorem regularKernel_read {g : RegularTracks D → ℝ} (hg : Measurable g)
    (P : Model D) (N : MarkedPRM α μ F) :
    Measurable (fun z => ∫ y, g y ∂regularKernel P N z) :=
  (hg.stronglyMeasurable.integral_kernel (κ := regularKernel P N)).measurable


end Unified.Theory11

-- JointLaw
#check Unified.Theory11.Starts
#print axioms Unified.Theory11.Starts
#check Unified.Theory11.Tracks
#print axioms Unified.Theory11.Tracks
#check Unified.Theory11.shared
#print axioms Unified.Theory11.shared
#check Unified.Theory11.jointKernel
#print axioms Unified.Theory11.jointKernel
#check Unified.Theory11.jointFuture
#print axioms Unified.Theory11.jointFuture
#check Unified.Theory11.RegularTracks
#print axioms Unified.Theory11.RegularTracks
#check Unified.Theory11.denseOrder
#print axioms Unified.Theory11.denseOrder
#check Unified.Theory11.pairShift
#print axioms Unified.Theory11.pairShift
#check Unified.Theory11.regularShift
#print axioms Unified.Theory11.regularShift
#check Unified.Theory11.regularKernel
#print axioms Unified.Theory11.regularKernel
#check Unified.Theory11.shared_meas
#print axioms Unified.Theory11.shared_meas
#check Unified.Theory11.noise_meas
#print axioms Unified.Theory11.noise_meas
#check Unified.Theory11.shared_fixed
#print axioms Unified.Theory11.shared_fixed
#check Unified.Theory11.jointKernel_markov
#print axioms Unified.Theory11.jointKernel_markov
#check Unified.Theory11.jointKernel_event
#print axioms Unified.Theory11.jointKernel_event
#check Unified.Theory11.jointKernel_bind
#print axioms Unified.Theory11.jointKernel_bind
#check Unified.Theory11.jointFuture_meas
#print axioms Unified.Theory11.jointFuture_meas
#check Unified.Theory11.jointFuture_law
#print axioms Unified.Theory11.jointFuture_law
#check Unified.Theory11.jointFuture_cond
#print axioms Unified.Theory11.jointFuture_cond
#check Unified.Theory11.jointFuture_restrict
#print axioms Unified.Theory11.jointFuture_restrict
#check Unified.Theory11.test_bind
#print axioms Unified.Theory11.test_bind
#check Unified.Theory11.jointFuture_test
#print axioms Unified.Theory11.jointFuture_test
#check Unified.Theory11.denseOrder_meas
#print axioms Unified.Theory11.denseOrder_meas
#check Unified.Theory11.denseOrder_iff
#print axioms Unified.Theory11.denseOrder_iff
#check Unified.Theory11.regularOrder_meas
#print axioms Unified.Theory11.regularOrder_meas
#check Unified.Theory11.pairShift_meas
#print axioms Unified.Theory11.pairShift_meas
#check Unified.Theory11.pairShift_eq
#print axioms Unified.Theory11.pairShift_eq
#check Unified.Theory11.pairShift_test
#print axioms Unified.Theory11.pairShift_test
#check Unified.Theory11.lift_exists
#print axioms Unified.Theory11.lift_exists
#check Unified.Theory11.regularKernel_map
#print axioms Unified.Theory11.regularKernel_map
#check Unified.Theory11.regularKernel_markov
#print axioms Unified.Theory11.regularKernel_markov
#check Unified.Theory11.regularKernel_order
#print axioms Unified.Theory11.regularKernel_order
#check Unified.Theory11.jointKernel_dense
#print axioms Unified.Theory11.jointKernel_dense
#check Unified.Theory11.regularShift_law
#print axioms Unified.Theory11.regularShift_law
#check Unified.Theory11.regularShift_test
#print axioms Unified.Theory11.regularShift_test
#check Unified.Theory11.restart_pair_test
#print axioms Unified.Theory11.restart_pair_test
#check Unified.Theory11.jointKernel_read
#print axioms Unified.Theory11.jointKernel_read
#check Unified.Theory11.regularKernel_read
#print axioms Unified.Theory11.regularKernel_read
