import Unified.Local16.StrongSharedKernel

/-! Deterministic cuts of a pair under the *same* input. The two
coordinates below use one copy of the future array. -/
open MeasureTheory ProbabilityTheory Set Filter TopologicalSpace
open scoped NNReal ENNReal ProbabilityTheory Topology
open Unified Unified.Local16 Unified.Local16.Strong SheTheorem
open G23.JointLaw (Regular WhiteData MarkedData WhiteLaw MarkedLaw whiteRecord white_meas cell)
open Group17.StableArray
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
noncomputable section
namespace DotIntegrals.Localized
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} {f : Reader E}

abbrev States := State × State

def states (f : Reader E) (p : States) (r : ℝ≥0) (w : E) : States :=
  ((f (p.1,w)).val r,(f (p.2,w)).val r)

def advance (f : Reader E) (t : ℝ≥0) (z : States × E) : States :=
  states f z.1 t z.2

theorem advance_meas (hf : Measurable f) (t : ℝ≥0) : Measurable (advance f t) := by
  have ev : Measurable (fun x : Cad => x.val t) :=
    (measurable_pi_apply t).comp measurable_subtypeVal
  exact (ev.comp (hf.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).prodMk
    (ev.comp (hf.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))

theorem states_meas (hf : Measurable f) (p : States) (r : ℝ≥0) :
    Measurable (states f p r) :=
  (advance_meas hf r).comp ((measurable_const (a:=p)).prodMk measurable_id)

structure Flow (ρ : Measure E) (f : Reader E) : Prop where
  meas : Measurable f
  ordered : ∀ x y : State, x.toMeasure ≤ y.toMeasure →
    ∀ᵐ a ∂ρ, Dom (f (x,a)).val (f (y,a)).val
  joint : ∀ (p : States) (r t : ℝ≥0),
    ρ.map (states f p (r+t)) =
      ((ρ.map (states f p r)).prod ρ).map (advance f t)

theorem from_input {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure ρ]
    {input : Ω → E} {future : ℝ≥0 → Ω → E}
    (hf : Measurable f) (ho : ∀ x y : State, x.toMeasure ≤ y.toMeasure →
      ∀ᵐ a ∂ρ, Dom (f (x,a)).val (f (y,a)).val)
    (hp : MeasurePreserving input P ρ) (hu : ∀ r, MeasurePreserving (future r) P ρ)
    (hi : ∀ p r, IndepFun (states f p r ∘ input) (future r) P)
    (he : ∀ (x : State) r, ∀ᵐ w ∂P, ∀ t,
      (f (x,input w)).val (r+t) = (f ((f (x,input w)).val r,future r w)).val t) :
    Flow ρ f := by
  refine ⟨hf,ho,?_⟩
  intro p r t
  let X := states f p r ∘ input
  let Z := fun w => (X w, future r w)
  have mX : Measurable X := (states_meas hf p r).comp hp.measurable
  have mZ : Measurable Z := mX.prodMk (hu r).measurable
  have jm : P.map Z = (ρ.map (states f p r)).prod ρ := by
    have hh := (hi p r).map_prod_eq_prod_map_map mX.aemeasurable (hu r).measurable.aemeasurable
    rw [← Measure.map_map (states_meas hf p r) hp.measurable,
      hp.map_eq,(hu r).map_eq] at hh
    exact hh
  calc
    _ = P.map (states f p (r+t) ∘ input) := by
      rw [← Measure.map_map (states_meas hf p (r+t)) hp.measurable,hp.map_eq]
    _ = P.map (advance f t ∘ Z) := by
      apply Measure.map_congr
      filter_upwards [he p.1 r,he p.2 r] with w h1 h2
      exact Prod.ext (h1 t) (h2 t)
    _ = _ := by rw [← Measure.map_map (advance_meas hf t) mZ,jm]

section Independence
open Stable
variable {Ω₁ : Type*} [m : MeasurableSpace Ω₁] {P₁ : Measure Ω₁} [IsProbabilityMeasure P₁]
    {F : Filtration ℝ≥0 m} [F.IsComplete P₁] {δ : Index}
omit [F.IsComplete P₁] in
theorem white_pair_indep {ι : Type*} (W : WhiteNoise P₁ F) (r : ℝ≥0)
    (A : ι → NoiseSet) (ha : ∀ i p, p ∈ (A i).carrier → (r:ℝ) < p.1)
    {V : Ω₁ → States} (hv : Measurable[F r] V) :
    IndepFun V (fun w i => Gaussian.driver W (A i) w) P₁ := by
  have hi (i) : Measurable[futureNoise W.value r] (W.value (A i)) :=
    Measurable.of_comap_le (le_iSup
      (fun B : {B : NoiseSet // ∀ p ∈ B.carrier, (r:ℝ) < p.1} =>
        MeasurableSpace.comap (W.value B.val) inferInstance) ⟨A i,ha i⟩)
  have hm : Measurable[futureNoise W.value r] (fun w i => Gaussian.driver W (A i) w) := by
    let := futureNoise W.value r
    exact measurable_pi_iff.mpr fun i => (hi i).const_mul (Real.sqrt 2)
  exact indep_of_indep_of_le (W.future r) hv.comap_le hm.comap_le


theorem marked_pair_indep (D : MarkedPRM δ P₁ F) (r : ℝ≥0) {V : Ω₁ → States}
    (hv : Measurable[(⨆ A : {A : Window δ // ∀ p ∈ A.carrier, p.1 ≤ r},
      MeasurableSpace.comap (D.count A.val) inferInstance) ⊔ nulls P₁] V) :
    IndepFun V (futureArray D r) P₁ := by
  rcases eq_or_lt_of_le (show 0 ≤ r from zero_le) with h|hr
  · subst r
    have hx : Measurable[F 0] V := hv.mono (sup_le
      (iSup_le fun A => (D.past _ A.val A.property).comap_le)
      (MeasurableSpace.generateFrom_le fun _ hs =>
        Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P₁) hs 0)) le_rfl
    have hi := future_indep D 0 le_rfl
    simp only [Rat.cast_zero,Real.toNNReal_zero] at hi
    apply indep_of_indep_of_le hi hx.comap_le
    exact (futureArray_meas_eval D 0 (c:=.future 0)
      (fun t ht => by change (↑(0:ℚ):ℝ) < (t:ℝ); simpa using NNReal.coe_lt_coe.mpr ht)).comap_le
  let I := {q : ℚ // 0 ≤ q ∧ (q:ℝ) < (r:ℝ)}
  let H (i : I) := F (i.val:ℝ).toNNReal
  have hi (i : I) : Indep (H i) (MeasurableSpace.comap (futureArray D r) inferInstance) P₁ := by
    apply indep_of_indep_of_le_right (future_indep D i.val i.property.1)
    exact (futureArray_meas_eval D r (c:=.future i.val)
      (fun t ht => i.property.2.trans (NNReal.coe_lt_coe.mpr ht))).comap_le
  have hmono : Monotone H := fun _ _ h => F.mono (Real.toNNReal_mono (Rat.cast_le.mpr h))
  have hi' := indep_iSup_of_monotone hi (fun _ => F.le _)
    (futureArray_meas_filtered D r).comap_le hmono
  refine indep_of_indep_of_le_left hi' (hv.comap_le.trans (sup_le (iSup_le ?_) ?_))
  · exact fun A => (marked_count_left D r hr A.val A.property).comap_le
  · let o : I := ⟨0,le_rfl,by simpa using NNReal.coe_lt_coe.mpr hr⟩
    apply le_trans _ (le_iSup H o)
    exact MeasurableSpace.generateFrom_le fun _ h =>
      Filtration.IsComplete.measurableSet_of_null (𝓕:=F) (μ:=P₁) h _

end Independence
end DotIntegrals.Localized
end
