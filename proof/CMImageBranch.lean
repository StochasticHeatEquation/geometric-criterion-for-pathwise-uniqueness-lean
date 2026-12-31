import CMImagePast

/-! Restrict the actual translation to any success event S observed by
the right cut. The event and its image have measurable tests at the same
cut, the weight is preserved pointwise on the event, and the density is
bounded above and below independently of the physical rectangle. -/
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem
open scoped NNReal ENNReal RealInnerProductSpace
open SHEClosed.Actual SHEClosed.Actual.Limit SHEClosed.Actual.Tight Unified
namespace DotCM.Mix
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} (W : WhiteNoise P F)
open G23.JointLaw (WhiteData whiteRecord white_meas)
open Group17.StableArray (Sheet startQ stopQ)
open Unified.Local16

def plus (B : NoiseSet) (Z w : WhiteData → ℝ) (R : ℝ) (S : Set WhiteData) :=
  S ∩ {a | |Z a| ≤ R} ∩ {a | Z (edit B a) = Z a + 1} ∩ {a | w (edit B a) = w a}

def minus (B : NoiseSet) (C : Set WhiteData) := undo B ⁻¹' C

def weight (Z : WhiteData → ℝ) (D : Set WhiteData) :=
  D.indicator (fun a => Real.exp (Z a-1/2))

def cap (R : ℝ) := Real.exp (R+1/2)

theorem minus_eq (B : NoiseSet) (C : Set WhiteData) : minus B C = edit B '' C := by
  ext a
  exact ⟨fun h => ⟨undo B a,h,edit_right B a⟩,by
    rintro ⟨b,hb,rfl⟩
    change undo B (edit B b) ∈ C
    rwa [edit_left B b]⟩

theorem weight_meas {Z : WhiteData → ℝ} (hz : Measurable Z) {D : Set WhiteData}
    (hd : MeasurableSet D) : Measurable (weight Z D) :=
  (hz.sub_const _).exp.indicator hd

theorem weight_nonneg (Z : WhiteData → ℝ) (D : Set WhiteData) (a : WhiteData) :
    0 ≤ weight Z D a := indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _

theorem weight_bounds (B : NoiseSet) (Z w : WhiteData → ℝ) (R : ℝ) (S : Set WhiteData) :
    let D := minus B (plus B Z w R S)
    (∀ a ∉ D, weight Z D a = 0) ∧
    ∀ a ∈ D, (cap R)⁻¹ ≤ weight Z D a ∧ weight Z D a ≤ cap R := by
  intro D
  refine ⟨fun _ h => indicator_of_notMem h _,?_⟩
  intro a ha
  rw [weight,indicator_of_mem ha,cap,← Real.exp_neg]
  rw [show D = _ from minus_eq B (plus B Z w R S)] at ha
  obtain ⟨b,hb,rfl⟩ := ha
  have h := abs_le.mp (show |Z b| ≤ R from hb.1.1.2)
  rw [show Z (edit B b) = Z b + 1 from hb.1.2,Real.exp_le_exp,Real.exp_le_exp]
  constructor <;> linarith

theorem weight_integral {M : Measure WhiteData} (B : NoiseSet)
    {Z : WhiteData → ℝ} (hz : Measurable Z)
    (hl : M.map (edit B) = M.withDensity (tilt ∘ Z))
    {C : Set WhiteData} (hc : MeasurableSet C) {d : WhiteData → ℝ} (hd : Measurable d) :
    (∫ a, C.indicator (d ∘ edit B) a ∂M) =
    ∫ a, weight Z (minus B C) a * d a ∂M := by
  have hm : MeasurableSet (minus B C) := undo_meas B hc
  have he : C.indicator (d ∘ edit B) = (minus B C).indicator d ∘ edit B := by
    funext a
    by_cases h : a ∈ C <;> simp [indicator,minus,edit_left B a,h]
  rw [he]
  simp only [Function.comp_apply]
  rw [← integral_map (edit_meas B).aemeasurable (hd.indicator hm).aestronglyMeasurable,
    hl,integral_withDensity_eq_integral_toReal_smul (tilt_meas.comp hz)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)) _]
  apply integral_congr_ae
  filter_upwards with a
  by_cases h : a ∈ minus B C <;>
    simp [weight,indicator,h,tilt,ENNReal.toReal_ofReal (Real.exp_pos _).le,smul_eq_mul]

variable [F.IsComplete P]

set_option maxHeartbeats 1200000 in
theorem gaussian_input_branch (B : NoiseSet) (hB : 0 < volume.real B.carrier)
    {s t : ℝ≥0} (hst : s ≤ t)
    (hs : ∀ p ∈ B.carrier, (s:ℝ) < p.1) (ht : ∀ p ∈ B.carrier, p.1 ≤ (t:ℝ))
    {w : WhiteData → ℝ} (hw : Measurable[arrayPast W s] w)
    {S : Set WhiteData} (hS : MeasurableSet[arrayPast W t] S)
    {R : ℝ} (hR : 0 ≤ R) :
    let M := P.map (whiteRecord W)
    ∃ Z : WhiteData → ℝ, Measurable[arrayPast W t] Z ∧
      (∀ᵐ ω ∂P, Z (whiteRecord W ω) = W.value B ω / Real.sqrt (volume.real B.carrier)) ∧
      let C := plus B Z w R S
      let D := minus B C
      let L := weight Z D
      1 ≤ cap R ∧ MeasurableSet[arrayPast W t] C ∧ MeasurableSet[arrayPast W t] D ∧
      @Measurable _ _ (arrayPast W t) (arrayPast W t) (edit B) ∧
      @Measurable _ _ (arrayPast W t) (arrayPast W t) (undo B) ∧
      Function.LeftInverse (undo B) (edit B) ∧ Function.RightInverse (undo B) (edit B) ∧
      Set.InjOn (edit B) C ∧ D = edit B '' C ∧ C ⊆ S ∧
      (∀ a ∈ C, w (edit B a) = w a ∧ Z (edit B a) = Z a + 1) ∧
      (∀ᵐ a ∂M, a ∈ C ↔ a ∈ S ∧ |Z a| ≤ R) ∧
      Measurable L ∧ (∀ a, 0 ≤ L a) ∧ (∀ a ∉ D, L a = 0) ∧
      (∀ a ∈ D, (cap R)⁻¹ ≤ L a ∧ L a ≤ cap R) ∧
      ∀ d : WhiteData → ℝ, Measurable d → (∃ c, ∀ a, ‖d a‖ ≤ c) →
        Integrable (C.indicator (d ∘ edit B)) M ∧ Integrable (fun a => L a * d a) M ∧
        (∫ a, C.indicator (d ∘ edit B) a ∂M) = ∫ a, L a * d a ∂M := by
  intro M
  obtain ⟨Z,hz,he⟩ := read_unit W B
  have mz := unit_past W B ht hz he
  refine ⟨Z,mz,ae_of_ae_map (total_meas W).aemeasurable he,?_⟩
  let C := plus B Z w R S
  let D := minus B C
  let L := weight Z D
  have hw' := hw.mono (arrayPast_mono W hst) le_rfl
  have ma : Measurable[arrayPast W t] (fun a => |Z a|) := by
    let : MeasurableSpace WhiteData := arrayPast W t
    simpa only [Real.norm_eq_abs] using mz.norm
  have hC : MeasurableSet[arrayPast W t] C :=
    ((hS.inter (measurableSet_le ma measurable_const)).inter
      (measurableSet_eq_fun (mz.comp (edit_past W t B)) (mz.add_const 1))).inter
      (measurableSet_eq_fun (hw'.comp (edit_past W t B)) hw')
  have hD : MeasurableSet[arrayPast W t] D := undo_past W t B hC
  have mc := arrayPast_le W t _ hC
  have ml : Measurable L := weight_meas hz (arrayPast_le W t _ hD)
  obtain ⟨hoff,hbound⟩ := weight_bounds B Z w R S
  have hc : 1 ≤ cap R := Real.one_le_exp_iff.mpr (by linarith)
  refine ⟨hc,hC,hD,edit_past W t B,undo_past W t B,edit_left B,edit_right B,
    (edit_left B).injective.injOn,minus_eq B C,fun _ ha => ha.1.1.1,
    fun _ ha => ⟨ha.2,ha.1.2⟩,?_,ml,weight_nonneg _ _,hoff,hbound,?_⟩
  · filter_upwards [edit_unit W B hB hz he,weight_fixed W B hs hw] with a h1 h2
    simp [C,plus,h1,h2]
  · rintro d hd ⟨c,hc'⟩
    letI : IsProbabilityMeasure M := map_probability (white_meas W)

    have hi : Integrable (d ∘ edit B) M := Integrable.of_bound
      (hd.comp (edit_meas B)).aestronglyMeasurable c (ae_of_all _ fun a => hc' _)
    have hl : Integrable L M := by
      apply Integrable.of_bound ml.aestronglyMeasurable (cap R)
      filter_upwards with a
      rw [Real.norm_eq_abs,abs_of_nonneg (weight_nonneg Z D a)]
      by_cases h : a ∈ D
      · exact (hbound _ h).2
      · exact (hoff _ h).trans_le (by linarith)
    exact ⟨hi.indicator mc,hl.mul_bdd hd.aestronglyMeasurable (ae_of_all _ hc'),
      weight_integral B hz (edit_law W B hB hz he) mc hd⟩

end DotCM.Mix
#check @DotCM.Mix.minus_eq
#print axioms DotCM.Mix.minus_eq
#check @DotCM.Mix.weight_meas
#print axioms DotCM.Mix.weight_meas
#check @DotCM.Mix.weight_nonneg
#print axioms DotCM.Mix.weight_nonneg
#check @DotCM.Mix.weight_bounds
#print axioms DotCM.Mix.weight_bounds
#check @DotCM.Mix.weight_integral
#print axioms DotCM.Mix.weight_integral
#check @DotCM.Mix.gaussian_input_branch
#print axioms DotCM.Mix.gaussian_input_branch
