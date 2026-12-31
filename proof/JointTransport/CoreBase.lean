import JointTransport.Raw

/- A standard Borel core, with the whole original filtered probability
space available on the source side only.  Both universes are arbitrary. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.JointTransport
open Stable Couple Local16.Strong
open G23.JointLaw (path path_meas path_agrees)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard

universe v u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {α : ℝ} {μ : FiniteMeasure ℝ}
    {X : Paths.Process Ω} {u₀ : Paths.Field Ω}

theorem indep_versions {ι E : Type*} [e : MeasurableSpace E] {U : MeasurableSpace Ω}
    {f g : ι → Ω → E} (he : ∀ i, g i =ᵐ[P] f i)
    (hi : Indep U (⨆ i, e.comap (f i)) P) : Indep U (⨆ i, e.comap (g i)) P := by
  letI : MeasurableSpace Ω := m
  have h : (⨆ i, e.comap (g i)) ≤ augment P (⨆ i, e.comap (f i)) := by
    refine iSup_le fun i => ?_
    rintro _ ⟨A,hA,rfl⟩
    refine ⟨f i ⁻¹' A,(le_iSup (fun j => e.comap (f j)) i) _ ⟨A,hA,rfl⟩,?_⟩
    filter_upwards [he i] with w hw
    simp [hw]
  rw [Indep_iff] at hi ⊢
  intro A B ha hb
  obtain ⟨C,hC,eq⟩ := h B hb
  have he' : A ∩ B =ᵐ[P] A ∩ C := by
    filter_upwards [eq] with w hw
    exact and_congr_right fun _ => hw
  rw [measure_congr he',measure_congr eq]
  exact hi A C ha hC

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]

theorem past_version {T : Type*} [MeasurableSpace T] {f g : Ω → T}
    {t : ℝ≥0} (hf : Measurable[F t] f) (he : g =ᵐ[P] f) : Measurable[F t] g := by
  intro S hS
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ:=P) (hf hS)
  filter_upwards [he] with w hw
  simp [hw]

theorem canonical_core {E : Type} [MeasurableSpace E] [StandardBorelSpace E] {U : Ω → E}
    (hd : Paths.WeakData P F α μ X u₀) (hu : Measurable U) :
    ∃ (B : Type v) (_ : MeasurableSpace B) (R : Measure B) (_ : IsProbabilityMeasure R)
      (H : Filtration ℝ≥0 (inferInstance : MeasurableSpace B)) (_ : H.IsComplete R)
      (_ : H.IsRightContinuous) (p : Ω → B) (x : B → Cad) (Z : B → E),
      Core R ∧ MeasurePreserving p P R ∧ (∀ t, @Measurable Ω B (F t) (H t) p) ∧
      Measurable x ∧ Adapted H (track x) ∧ (∀ᵐ w ∂P, ∀ t, (x (p w)).val t = X t w) ∧
      Measurable Z ∧ (∀ w, Z (p w) = U w) ∧
      (∀ {A : Type} [e : MeasurableSpace A] (f : B → A) (t : ℝ≥0), Measurable f →
        Measurable[F t] (f ∘ p) → Measurable[H t] f) := by
  let l (w : Ω) := ULift.up.{v} (path μ X w,U w)
  let L := P.map l
  haveI : StandardBorelSpace (ULift.{v} (Cad × E)) :=
    Stamp.standard_of_equiv MeasurableEquiv.ulift
  have ml : Measurable l := measurable_up.comp ((path_meas hd).prodMk hu)
  haveI : IsProbabilityMeasure L := (Measure.isProbabilityMeasure_map_iff ml.aemeasurable).mpr
    (inferInstanceAs (IsProbabilityMeasure P))
  haveI : P.IsComplete := Filtration.IsComplete.isComplete_measure F
  let B := NullMeasurableSpace (ULift.{v} (Cad × E)) L
  let p : Ω → B := l
  let H := common F F p p
  let x : B → Cad := fun z => z.down.1
  let Z : B → E := fun z => z.down.2
  have hp := completeMap (show MeasurePreserving l P L from ⟨ml,rfl⟩)
  have hx : Measurable x := ((measurable_fst.comp measurable_down).nullMeasurable (μ:=L)).measurable'
  have hZ : Measurable Z := ((measurable_snd.comp measurable_down).nullMeasurable (μ:=L)).measurable'
  have hxa : Adapted H (track x) := fun t =>
    common_meas ((measurable_pi_apply t).comp (measurable_subtypeVal.comp hx))
      (path_adapted hd t) (path_adapted hd t)
  have hR : IsProbabilityMeasure L.completion := ⟨measure_univ (μ:=L)⟩
  refine ⟨B,inferInstance,L.completion,hR,H,common_complete hp hp,inferInstance,p,x,Z,
    core_completion L,hp,common_left,hx,hxa,path_agrees hd,hZ,fun _ => rfl,?_⟩
  intro A e f t hf hm
  exact common_meas hf hm hm

end Unified.JointTransport

#check @Unified.JointTransport.indep_versions
#print axioms Unified.JointTransport.indep_versions
#check @Unified.JointTransport.past_version
#print axioms Unified.JointTransport.past_version
#check @Unified.JointTransport.canonical_core
#print axioms Unified.JointTransport.canonical_core
