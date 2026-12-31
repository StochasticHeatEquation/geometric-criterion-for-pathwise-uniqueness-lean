import L43.Whole
import L44.Flows
import SHEUnified.R2.CutInputValue
import SHEUnified.R2.StableSources

/-! Deterministic restart of the nonzero density input.
The old read includes the cut. All new emissions are integrated over
(0,h] after translation. No law of a translated noise enters these identities. -/

open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory11.Restart43.DensityCut
open Unified Unified.Stable Unified.Tail Unified.Theory10 Unified.Conv Unified.Couple.Lip
open SHEUnified.R2
open Unified.DotTakeover.L44 (Emission restart shiftBox shiftBox_embed translate_box sourceVector duration)
open scoped Unified.Conv
set_option maxHeartbeats 1200000

variable {Ω : Type*} {T l h s : ℝ≥0} {q r : Emission Ω}
    {φ : ℝ → ℝ} {B : ℝ}

/-- Literal translation of the input. Its integration measure is box h univ,
    which never charges the translated zero time. -/
def laterSource (l : ℝ≥0) (q : Emission Ω) (z : Ω × ℝ≥0 × ℝ) : ℝ :=
  q (z.1,shiftBox l z.2)

theorem after_read (l h : ℝ≥0) (q : Emission Ω) (ω : Ω) (f : ℝ≥0 × ℝ → ℝ) :
    sourceRead (l+h) f (afterSource l q) ω =
      sourceRead h (fun z => f (shiftBox l z)) (laterSource l q) ω := by
  let A := {z : ℝ≥0 × ℝ | l < z.1}
  have hA : MeasurableSet A := measurableSet_lt measurable_const measurable_fst
  have eq : (fun z => afterSource l q (ω,z) * f z) =
      A.indicator (fun z => q (ω,z) * f z) := by
    funext z
    by_cases hz : l < z.1
    · rw [indicator_of_mem (show z ∈ A from hz),afterSource,ite_eq_left hz]
    rw [indicator_of_notMem (show z ∉ A from hz),afterSource,ite_eq_right hz,zero_mul]
  unfold sourceRead
  rw [eq,integral_indicator hA]
  change (∫ z, q (ω,z) * f z ∂(box (l+h) univ).restrict {z : ℝ≥0 × ℝ | l < z.1}) = _
  rw [← translate_box,(shiftBox_embed l).integral_map]; rfl

theorem after_heat (l h : ℝ≥0) (q : Emission Ω) (ω : Ω) (φ : ℝ → ℝ) :
    sourceRead (l+h) (heatTest (l+h) φ) (afterSource l q) ω =
      sourceRead h (heatTest h φ) (laterSource l q) ω := by
  rw [after_read]
  unfold sourceRead
  apply integral_congr_ae
  filter_upwards with z
  rw [shiftBox,heat_translate]

theorem later_mass (hle : l+h ≤ T) {g : ℝ≥0 × ℝ → ℝ}
    (hg : Integrable g (box T univ)) :
    Integrable (fun z => g (shiftBox l z)) (box h univ) := by
  have hi := (hg.mono_measure (box_mono hle univ)).mono_measure
    (Measure.restrict_le_self (s:={z : ℝ≥0 × ℝ | l < z.1}))
  rw [← translate_box,(shiftBox_embed l).integrable_map_iff] at hi
  exact hi

theorem later_ae (hle : l+h ≤ T) {G : ℝ≥0 × ℝ → Prop}
    (hg : ∀ᵐ z ∂box T univ, G z) :
    ∀ᵐ z ∂box h univ, G (shiftBox l z) := by
  have hi : ∀ᵐ z ∂(box (l+h) univ).restrict {z : ℝ≥0 × ℝ | l < z.1}, G z :=
    ae_restrict_of_ae (ae_mono (box_mono hle univ) hg)
  rw [← translate_box,(shiftBox_embed l).ae_map_iff] at hi
  exact hi

/-- This equality also works for the fixed killed potential, since the
    time translation preserves the lag and the two spatial arguments. -/
theorem after_duration (K : ℝ × ℝ → ℝ → ℝ) (l : ℝ≥0) (q : Emission Ω) (ω : Ω)
    (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    duration K (afterSource l q) ω (tr l p) =
      duration K (laterSource l q) ω p := by
  have ht : (tr l p).1.toNNReal = l + p.1.toNNReal := by
    apply NNReal.eq
    simp [tr,Real.coe_toNNReal _ hp,Real.coe_toNNReal _ (add_nonneg l.coe_nonneg hp)]
  let f := fun z : ℝ≥0 × ℝ => K ((tr l p).1-z.1,z.2) (tr l p).2
  unfold duration Theory10.Window.lag
  rw [ht]
  change sourceRead (l+p.1.toNNReal) f (afterSource l q) ω = _
  rw [after_read]
  unfold sourceRead
  apply integral_congr_ae
  filter_upwards with z
  simp only [f,shiftBox,tr,Prod.fst_add,Prod.snd_add,zero_add,
    NNReal.coe_add,add_sub_add_left_eq_sub]

theorem after_kernel (O : Option (ℝ × ℝ)) (l : ℝ≥0) (q : Emission Ω) (ω : Ω)
    (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    densityKernel O (afterSource l q) ω (tr l p) =
      densityKernel O (laterSource l q) ω p :=
  after_duration (fun d x => stableKernel O d.1 d.2 x) l q ω p hp

theorem after_flow (l : ℝ≥0) (q : Emission Ω) (ω : Ω) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    sourceFlow (afterSource l q) ω (tr l p) = sourceFlow (laterSource l q) ω p :=
  after_kernel none l q ω p hp

theorem state_read (l h : ℝ≥0) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (q : Emission Ω) (φ : ℝ → ℝ) (ω : Ω) :
    massRead (heatTest (l+h) φ) l (Y l ω) +
      sourceRead (l+h) (heatTest (l+h) φ) (afterSource l q) ω =
    densityStart h (heatTest h) (Y l) (laterSource l q) φ ω := by
  rw [after_heat]
  simp only [densityStart,startRead,Pi.add_apply]
  apply congrArg (fun v : ℝ => v + sourceRead h (heatTest h φ) (laterSource l q) ω)
  unfold massRead
  apply integral_congr_ae
  filter_upwards with y
  simpa only [add_zero] using heat_translate l 0 h y φ

/-- This consumes the exact K on the right side of read_split. -/
theorem combine_read (l h : ℝ≥0) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) (q : Emission Ω) :
    (fun φ ω => massRead (heatTest (l+h) φ) l (Y l ω) +
      sourceRead h (heatTest h φ) (laterSource l q) ω) =
    densityStart h (heatTest h) (Y l) (laterSource l q) := by
  funext φ ω
  simpa only [after_heat] using state_read l h Y q φ ω

theorem state_flow (l : ℝ≥0) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (q : Emission Ω) (ω : Ω) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    HeatStart.evolve (Y l ω) ((tr l p).1-l) (tr l p).2 +
      sourceFlow (afterSource l q) ω (tr l p) =
    (startFlow (Y l) + sourceFlow (laterSource l q)) ω p := by
  rw [after_flow l q ω p hp]
  simp only [tr,Prod.fst_add,Prod.snd_add,zero_add,add_sub_cancel_left,
    Pi.add_apply,startFlow]

/-- Split a terminal heat read on each path with finite mass. The first
    summand uses the test propagated to l, including its lag-zero value. -/
theorem read_cut {ω : Ω}
    (hm : Integrable (fun z => q (ω,z)) (box (l+h) univ))
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B) :
    sourceRead (l+h) (heatTest (l+h) φ) q ω =
      sourceRead l (heatTest l (fun y => heatTest (l+h) φ (l,y))) q ω +
      sourceRead (l+h) (heatTest (l+h) φ) (afterSource l q) ω := by
  have hs : l ≤ l+h := le_self_add
  exact cut_density_value hs (f:=heatTest (l+h) φ)
    (g:=heatTest l (fun y => heatTest (l+h) φ (l,y))) (k:=heatTest (l+h) φ)
    ⟨heatTest_meas _ hφ,B,heatTest_bound _ hφ hB⟩
    (fun z hz => (free_test_composition hs hφ hB hz z.2).symm)
    (fun _ _ => rfl) hm

theorem start_cut (ξ : Ω → FiniteMeasure ℝ) {ω : Ω}
    (hm : Integrable (fun z => q (ω,z)) (box (l+h) univ))
    (hφ : Measurable φ) (hB : ∀ y, ‖φ y‖ ≤ B) :
    densityStart (l+h) (heatTest (l+h)) ξ q φ ω =
      densityStart l (heatTest l) ξ q (fun y => heatTest (l+h) φ (l,y)) ω +
      sourceRead h (heatTest h φ) (laterSource l q) ω := by
  have hs : l ≤ l+h := le_self_add
  have h0 : startRead ξ (heatTest (l+h) φ) ω =
      startRead ξ (heatTest l (fun y => heatTest (l+h) φ (l,y))) ω := by
    unfold startRead massRead
    exact integral_congr_ae (ae_of_all _ fun y =>
      (free_test_composition hs hφ hB bot_le y).symm)
  simp only [densityStart,Pi.add_apply]
  rw [h0,read_cut hm hφ hB,after_heat,add_assoc]

/-- Test a column after excising the old observations. -/
def testColumn (T : ℝ≥0) (x : Space) (z : ℝ≥0 × ℝ) : ℝ :=
  ⟪x,Conv.atom T z.1 z.2⟫

theorem testColumn_bounded (T : ℝ≥0) (x : Space) : BTest (testColumn T x) := by
  obtain ⟨C,hC⟩ := Conv.atom_bdd T
  have hcont : Continuous (fun y : Space => ⟪x,y⟫) := continuous_const.inner continuous_id
  refine ⟨hcont.measurable.comp (Conv.measurable_atom T),‖x‖ * C,fun z => ?_⟩
  exact (norm_inner_le_norm (𝕜:=ℝ) x (Conv.atom T z.1 z.2)).trans
    (mul_le_mul_of_nonneg_left (hC z.1 z.2) (norm_nonneg _))

theorem output_read {ω : Ω} (hm : Integrable (fun z => q (ω,z)) (box T univ))
    (x : Space) :
    ⟪x,sourceVector freeHeat T q ω⟫ = sourceRead T (testColumn T x) q ω :=
  density_output_read hm x

theorem column_cut {ω : Ω}
    (hm : Integrable (fun z => q (ω,z)) (box (l+h) univ)) (x : Space) :
    sourceRead (l+h) (testColumn (l+h) (x-past l x)) q ω =
      sourceRead l (heatTest l (restartTest (l+h) l x)) q ω +
      sourceRead (l+h) (testColumn (l+h) x) (afterSource l q) ω := by
  refine cut_density_value (s:=l) (t:=l+h) le_self_add
    (g:=heatTest l (restartTest (l+h) l x)) (k:=testColumn (l+h) x)
    (testColumn_bounded (l+h) (x-past l x)) ?_ ?_ hm
  · intro z hz
    exact restart_test_value (l+h) l z.1 hz x z.2
  intro z hz
  unfold testColumn
  rw [inner_sub_left,past_inner,future_start_projection _ _ _ hz.le,
    inner_zero_right,sub_zero]

theorem masked_mass {ω : Ω} (l : ℝ≥0)
    (hm : Integrable (fun z => q (ω,z)) (box T univ)) :
    Integrable (fun z => afterSource l q (ω,z)) (box T univ) := by
  have he : (fun z => afterSource l q (ω,z)) =
      (Prod.fst ⁻¹' Ioi l : Set (ℝ≥0 × ℝ)).indicator (fun z => q (ω,z)) := by
    funext z
    by_cases h : l < z.1 <;> simp [afterSource,h]
  rw [he]
  exact hm.indicator (measurable_fst measurableSet_Ioi)

/-- Absolute-time input identity in exactly the subtraction convention
    used by the existing noise projection. -/
theorem input_pair (ξ : Ω → FiniteMeasure ℝ) {ω : Ω}
    (hm : Integrable (fun z => q (ω,z)) (box (l+h) univ))
    (x : Space) :
    ⟪x - past l x,Conv.init (l+h) (ξ ω) + sourceVector freeHeat (l+h) q ω⟫ =
      densityStart l (heatTest l) ξ q (restartTest (l+h) l x) ω +
      ⟪x,sourceVector freeHeat (l+h) (afterSource l q) ω⟫ := by
  have ha := masked_mass l hm
  rw [inner_add_right,initial_pair,output_read hm,output_read ha,column_cut hm]
  simp only [densityStart,startRead,Pi.add_apply,add_assoc]

theorem test_move (l h : ℝ≥0) (x : Space) (z : ℝ≥0 × ℝ) :
    testColumn (l+h) (move (-(l:ℝ)) x) (shiftBox l z) = testColumn h x z := by
  unfold testColumn shiftBox
  rw [move_inner,move_atom]

/-- Move both contributions to the new clock, including the actual
    post-cut measure. This is equality of L² vectors. -/
theorem state_vector (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) {ω : Ω}
    (hm : Integrable (fun z => q (ω,z)) (box (l+h) univ)) :
    move l (measureOutput (l+h) l (Y l ω) +
      sourceVector freeHeat (l+h) (afterSource l q) ω) =
    Conv.init h (Y l ω) + sourceVector freeHeat h (laterSource l q) ω := by
  have ha := masked_mass l hm
  have hloc : Integrable (fun z => laterSource l q (ω,z)) (box h univ) :=
    later_mass (l:=l) (h:=h) le_rfl hm
  have he (x : Space) :
      ⟪x,move l (measureOutput (l+h) l (Y l ω) +
        sourceVector freeHeat (l+h) (afterSource l q) ω)⟫ =
      ⟪x,measureOutput h 0 (Y l ω) + sourceVector freeHeat h (laterSource l q) ω⟫ := by
    rw [← move_inner,inner_add_right,inner_add_right,measure_output_read,
      measure_output_read,output_read ha,output_read hloc,after_read]
    apply congrArg₂ (· + ·)
    · apply integral_congr_ae
      filter_upwards with y
      simpa only [testColumn,shiftBox,add_zero] using test_move l h x (0,y)
    unfold sourceRead
    apply integral_congr_ae
    filter_upwards with z
    rw [test_move]
  apply Conv.basis.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact he (Conv.basis i)

variable [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m} {P : Measure Ω}

theorem segment_density (hle : l+h ≤ T) (hq : Density F P T q) :
    Density (restart F l) P h (laterSource l q) := by
  refine ⟨hq.meas.comp (measurable_fst.prodMk
    ((shiftBox_embed l).measurable.comp measurable_snd)),?_,?_⟩
  · intro s hs y
    rw [restart,Shift.const]
    exact hq.known (l+s) ((add_le_add_right hs l).trans hle) y
  filter_upwards [hq.mass] with ω hw
  exact later_mass hle hw

theorem segment_square (hle : l+h ≤ T)
    (hsq : ∀ᵐ ω ∂P, MemLp (fun z => q (ω,z)) 2 (box T univ)) :
    ∀ᵐ ω ∂P, MemLp (fun z => laterSource l q (ω,z)) 2 (box h univ) := by
  filter_upwards [hsq] with ω hw
  have hi := (hw.mono_measure (box_mono hle univ)).mono_measure
    (Measure.restrict_le_self (s:={z : ℝ≥0 × ℝ | l < z.1}))
  rw [← translate_box] at hi
  exact hi.comp_of_map (shiftBox_embed l).measurable.aemeasurable

theorem segment_order (hle : l+h ≤ T) {U : Set ℝ}
    (ho : ∀ᵐ ω ∂P, ∀ᵐ z ∂box T univ,
      0 ≤ q (ω,z) ∧ q (ω,z) ≤ r (ω,z) ∧ (z.2 ∉ U → q (ω,z) = 0)) :
    ∀ᵐ ω ∂P, ∀ᵐ z ∂box h univ,
      0 ≤ laterSource l q (ω,z) ∧ laterSource l q (ω,z) ≤ laterSource l r (ω,z) ∧
      (z.2 ∉ U → laterSource l q (ω,z) = 0) := by
  filter_upwards [ho] with ω hw
  exact later_ae hle hw

/-- The precise deterministic argument he of free_state_subtract.
    The same local source can be used for every s ≤ h. -/
theorem read_split (hle : l+h ≤ T) (hq : Density F P T q) (ξ : Ω → FiniteMeasure ℝ)
    (hs : s ≤ h) :
    ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ y, ‖φ y‖ ≤ B) →
      densityStart (l+s) (heatTest (l+s)) ξ q φ =ᵐ[P]
        densityStart l (heatTest l) ξ q (fun y => heatTest (l+s) φ (l,y)) +
        sourceRead s (heatTest s φ) (laterSource l q) := by
  intro φ hφ B hB
  filter_upwards [hq.mass] with ω hm
  exact start_cut ξ (hm.mono_measure (box_mono ((add_le_add_right hs l).trans hle) univ))
    hφ hB

/-- The deterministic difference between restart and full read is
    precisely the signed discrepancy at l. This retains any stochastic
    part of the actual state Y l, without assuming that discrepancy is zero. -/
theorem read_balance (hle : l+h ≤ T) (hq : Density F P T q)
    (ξ : Ω → FiniteMeasure ℝ) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) :
    ∀ᵐ ω ∂P, ∀ s ≤ h, ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ y, ‖φ y‖ ≤ B) →
      densityStart (l+s) (heatTest (l+s)) ξ q φ ω -
        densityStart s (heatTest s) (Y l) (laterSource l q) φ ω =
      densityStart l (heatTest l) ξ q (fun y => heatTest (l+s) φ (l,y)) ω -
        massRead (heatTest (l+s) φ) l (Y l ω) := by
  filter_upwards [hq.mass] with ω hm s hs φ hφ B hB
  have hi := hm.mono_measure (box_mono ((add_le_add_right hs l).trans hle) univ)
  rw [start_cut ξ hi hφ hB,← combine_read l s Y q]
  ring

/-- All Hilbert tests and all prefixes on the same mass event. The
    right hand side cancels the old projected noise once the actual
    cut-state read is applied. -/
theorem vector_balance (hle : l+h ≤ T) (hq : Density F P T q)
    (ξ : Ω → FiniteMeasure ℝ) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) :
    ∀ᵐ ω ∂P, ∀ s ≤ h, ∀ x : Space,
      ⟪x - past l x,Conv.init (l+s) (ξ ω) + sourceVector freeHeat (l+s) q ω⟫ -
        ⟪move l x,Conv.init s (Y l ω) + sourceVector freeHeat s (laterSource l q) ω⟫ =
      densityStart l (heatTest l) ξ q (restartTest (l+s) l x) ω -
        ∫ y, restartTest (l+s) l x y ∂(Y l ω).toMeasure := by
  filter_upwards [hq.mass] with ω hm s hs x
  have hi := hm.mono_measure (box_mono ((add_le_add_right hs l).trans hle) univ)
  rw [← state_vector Y hi,(move (l:ℝ)).inner_map_map,input_pair ξ hi,
    inner_add_right,measure_output_read]
  unfold restartTest
  ring

/-- Representative on the shifted strip of the actual state plus its
    translated density term. No pointwise version of arbitrary Lp elements
    is required. -/
theorem strip_input (hle : l+h ≤ T) (hq : Density F P T q)
    (Y : ℝ≥0 → Ω → FiniteMeasure ℝ) (hs : s ≤ h) :
    ∀ᵐ ω ∂P,
      ⇑(move l (measureOutput (l+s) l (Y l ω) +
        sourceVector freeHeat (l+s) (afterSource l q) ω)) =ᵐ[Clock.spaceTime s]
      (startFlow (Y l) + sourceFlow (laterSource l q)) ω := by
  have hls := (add_le_add_right hs l).trans hle
  have hq' := segment_density hls hq
  filter_upwards [hq.mass,hq'.mass] with ω hm hm'
  rw [state_vector Y (hm.mono_measure (box_mono hls univ))]
  have hi := Conv.init_ae s (Y l ω)
  have he : ⇑(sourceVector freeHeat s (laterSource l q) ω) =ᵐ[Clock.spaceTime s]
      sourceFlow (laterSource l q) ω :=
    density_output_ae (hq'.meas.comp measurable_prodMk_left) hm'
  rw [spaceTime_eq] at hi he ⊢
  filter_upwards [hi,he,ae_restrict_of_ae (Lp.coeFn_add (Conv.init s (Y l ω))
    (sourceVector freeHeat s (laterSource l q) ω))] with p hp hp' ha
  rw [ha,Pi.add_apply,hp,hp']; rfl

/-- The ae version of the original StableSources information transports
    by itself, without upgrading it to pointwise knowledge. -/
theorem segment_known_ae (hle : l+h ≤ T)
    (hk : ∀ᵐ z ∂box T univ, Measurable[F z.1] (fun ω => q (ω,z))) :
    ∀ᵐ z ∂box h univ, Measurable[restart F l z.1] (fun ω => laterSource l q (ω,z)) := by
  filter_upwards [later_ae hle hk] with z hz
  rw [restart,Shift.const]
  exact hz

/-- The density constructor of the actual finite source. Both bases may
    contain insertions. Only the increment contributed by q is separated. -/
theorem finite_read_step (hle : l+h ≤ T) (hq : Density F P T q)
    (ξ : Ω → FiniteMeasure ℝ) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (R : MildSource F P T) (S : MildSource (restart F l) P h) :
    ∀ᵐ ω ∂P, ∀ s ≤ h, ∀ φ : ℝ → ℝ, Measurable φ → ∀ B : ℝ, (∀ y, ‖φ y‖ ≤ B) →
      stableStart ξ (.density R q hq) none (l+s) φ ω - stableStart ξ R none (l+s) φ ω =
      (stableStart ξ (.density R q hq) none l (fun y => heatTest (l+s) φ (l,y)) ω -
        stableStart ξ R none l (fun y => heatTest (l+s) φ (l,y)) ω) +
      (stableStart (Y l) (.density S (laterSource l q) (segment_density hle hq)) none s φ ω -
        stableStart (Y l) S none s φ ω) := by
  filter_upwards [hq.mass] with ω hm s hs φ hφ B hB
  have hi := hm.mono_measure (box_mono ((add_le_add_right hs l).trans hle) univ)
  simp only [stableStart,stableTest,sourceValue,Pi.add_apply,add_sub_cancel_left]
  rw [read_cut hi hφ hB,after_heat]

theorem finite_field_step (hle : l+h ≤ T) (hq : Density F P T q)
    (ξ : Ω → FiniteMeasure ℝ) (Y : ℝ≥0 → Ω → FiniteMeasure ℝ)
    (R : MildSource F P T) (S : MildSource (restart F l) P h)
    (ω : Ω) (p : ℝ × ℝ) (hp : 0 ≤ p.1) :
    stableInput ξ (.density R (afterSource l q) (after_source_density l hq)) none ω (tr l p) -
        stableInput ξ R none ω (tr l p) =
      stableInput (Y l) (.density S (laterSource l q) (segment_density hle hq)) none ω p -
        stableInput (Y l) S none ω p := by
  simp only [stableInput,sourceField,Pi.add_apply,add_sub_cancel_left]
  exact after_flow l q ω p hp

end Unified.Theory11.Restart43.DensityCut

open Unified.Theory11.Restart43.DensityCut
#check @segment_density
#check @read_split
#check @vector_balance
#check @strip_input
#check @finite_read_step
#check @finite_field_step
#print axioms Unified.Theory11.Restart43.DensityCut.segment_density
#print axioms Unified.Theory11.Restart43.DensityCut.segment_square
#print axioms Unified.Theory11.Restart43.DensityCut.segment_order
#print axioms Unified.Theory11.Restart43.DensityCut.segment_known_ae
#print axioms Unified.Theory11.Restart43.DensityCut.read_split
#print axioms Unified.Theory11.Restart43.DensityCut.combine_read
#print axioms Unified.Theory11.Restart43.DensityCut.state_flow
#print axioms Unified.Theory11.Restart43.DensityCut.state_vector
#print axioms Unified.Theory11.Restart43.DensityCut.read_balance
#print axioms Unified.Theory11.Restart43.DensityCut.vector_balance
#print axioms Unified.Theory11.Restart43.DensityCut.strip_input
#print axioms Unified.Theory11.Restart43.DensityCut.after_duration
#print axioms Unified.Theory11.Restart43.DensityCut.finite_read_step
#print axioms Unified.Theory11.Restart43.DensityCut.finite_field_step
