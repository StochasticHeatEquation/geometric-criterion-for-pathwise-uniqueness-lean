import Unified.Local16.StrongTimeArrayActual
import Unified.Local16.StrongOriginalActual
import Unified.ResolveCondition

/- Positive-probability events and all atoms of the current state. These
lemmas do not require disintegration of an atomless random start. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal
namespace Unified.Local16.Strong
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open SHEClosed.Actual (amplitude amplitude_pred)
open Gaussian Stable
open Shift (conditioned conditionWhite conditionPRM conditioned_apply condition_compensated)
open G23.JointLaw (whiteRecord WhiteData MarkedData WhiteLaw MarkedLaw)
open Group17.StableArray (fullArray futureArray exists_box)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {μ ν : State} {X : Paths.Process Ω} {u : Paths.Field Ω}
    {ξ : Ω → State} {γ : ℝ} {δ : Index} {B : Set Ω}

private theorem white_condition_field {W : WhiteNoise P F}
    (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    {H : ℝ≥0 → Ω → ℝ → ℝ} {K : ℝ≥0 → B → ℝ → ℝ} {f : ℝ → ℝ}
    (h : PredictableField F H) (hl : LocallySquareIntegrable P H)
    (hD : Shift.Dynamics P ξ X f (fun t ω => Real.sqrt 2 * localIntegral W h hl t ω))
    (k : PredictableField (Shift.conditionedFiltration hB) K)
    (he : K = fun t ω => H t ω.val) :
    ∃ kl : LocallySquareIntegrable (conditioned hB hp) K,
      Shift.Dynamics (conditioned hB hp) (fun ω => ξ ω.val) (fun t ω => X t ω.val) f
        (fun t ω => Real.sqrt 2 * localIntegral (conditionWhite W hB hp) k kl t ω) := by
  subst K
  refine ⟨Shift.Condition.white_local hB hp hl,hD.condition hB hp ?_⟩
  filter_upwards [Shift.Condition.compare_local W hB hp h hl] with ω hw t
  exact congrArg (Real.sqrt 2 * ·) (hw t)

theorem WhiteRandom.condition {W : WhiteNoise P F} {b : Fixed 2}
    (h : WhiteRandom W b γ ξ X u) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    WhiteRandom (conditionWhite W hB hp) b γ (fun w => ξ w.val)
      (fun t w => X t w.val) (fun t w => u t w.val) := by
  have d := h.data.condition hB hp
  refine ⟨h.range,d,?_⟩
  intro f hf
  have hg : PredictableField F (integrand 1 (amplitude b.scheme γ u) (fun p => f p.2)) :=
    predictable_integrand (amplitude_pred b.scheme γ h.data.predictable)
      1 (hf.1.continuous.measurable.comp measurable_snd)
  have hk : PredictableField (Shift.conditionedFiltration hB)
      (integrand 1 (amplitude b.scheme γ (fun t (w : B) => u t w.val)) (fun p => f p.2)) :=
    predictable_integrand (amplitude_pred b.scheme γ d.predictable)
      1 (hf.1.continuous.measurable.comp measurable_snd)
  obtain ⟨hl,he⟩ := h.equation f hf
  exact white_condition_field (W:=W) (f:=f)
    (K:=integrand 1 (amplitude b.scheme γ (fun t (w : B) => u t w.val)) (fun p => f p.2))
    hB hp hg hl he hk rfl

theorem MarkedRandom.condition {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (h : MarkedRandom D b γ ξ X u) (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    MarkedRandom (conditionPRM D hB hp) b γ (fun w => ξ w.val)
      (fun t w => X t w.val) (fun t w => u t w.val) := by
  refine ⟨h.range,h.data.condition hB hp,?_⟩
  intro f hf
  obtain ⟨I,hi,he⟩ := h.equation f hf
  exact ⟨fun t w => I t w.val,condition_compensated hi hB hp,
    he.condition hB hp (.of_forall fun _ _ => rfl)⟩

theorem marked_condition_array (D : MarkedPRM δ P F)
    (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0) :
    fullArray (conditionPRM D hB hp) .all =ᵐ[conditioned hB hp]
      (fun w => fullArray D .all w.val) := by
  have hi (i : Group17.StableArray.Sheet .all) :
      ∀ᵐ w ∂conditioned hB hp, (fullArray (conditionPRM D hB hp) .all w).1 i =
        (fullArray D .all w.val).1 i := by
    let s := Group17.StableArray.startQ i.val
    let t := Group17.StableArray.stopQ i.val
    have u := (exists_box (conditionPRM D hB hp) s t i.val.2.1 i.val.2.2).choose_spec
    have v := condition_compensated (exists_box D s t i.val.2.1 i.val.2.2).choose_spec hB hp
    exact (u.unique v).mono fun _ hw => hw t
  filter_upwards [ae_all_iff.mpr hi] with w hw using Prod.ext (funext hw) rfl

omit [F.IsComplete P] [F.IsRightContinuous] in
theorem of_conditioned {R : Ω → Prop} (hB : MeasurableSet[F 0] B) (hp : P B ≠ 0)
    (h : ∀ᵐ z ∂conditioned hB hp, R z.val) : ∀ᵐ w ∂P, w ∈ B → R w := by
  have he := ae_iff.mp h
  rw [conditioned_apply] at he
  have hz := (mul_eq_zero.mp he).resolve_left (ENNReal.inv_ne_zero.mpr (measure_ne_top P B))
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hz] with w hw hmem
  exact Classical.byContradiction fun hn => hw ⟨⟨w,hmem⟩,hn,rfl⟩

theorem white_random_atom {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhiteRandom W b γ ξ X u) {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (ν : State) :
    ∀ᵐ w ∂P, ξ w = ν → ∀ t, X t w = (f (ν,whiteRecord W w)).val t := by
  let B := {w | ξ w = ν}
  have hB : MeasurableSet[F 0] B := x.data.initial_measurable (measurableSet_singleton ν)
  by_cases hp : P B = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hp] with w hw h
    exact False.elim (hw h)
  apply of_conditioned hB hp
  have y := white_deterministic (μ:=ν) (x.condition hB hp)
    (ae_of_all _ fun w => w.property)
  filter_upwards [(white_original (b:=b) y hf).2] with w hw t using (hw t).symm

theorem marked_random_atom {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedRandom D b γ ξ X u) {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) (ν : State) :
    ∀ᵐ w ∂P, ξ w = ν → ∀ t, X t w = (f (ν,fullArray D .all w)).val t := by
  let B := {w | ξ w = ν}
  have hB : MeasurableSet[F 0] B := x.data.initial_measurable (measurableSet_singleton ν)
  by_cases hp : P B = 0
  · filter_upwards [measure_eq_zero_iff_ae_notMem.mp hp] with w hw h
    exact False.elim (hw h)
  apply of_conditioned hB hp
  have y := marked_deterministic (μ:=ν) (x.condition hB hp)
    (ae_of_all _ fun w => w.property)
  filter_upwards [(marked_original_map (b:=b) y hf).2,marked_condition_array D hB hp]
    with w hw h t
  rw [← h]
  exact (hw t).symm

theorem white_restart_on {W : WhiteNoise P F} {b : Fixed 2}
    (x : WhitePath W b.scheme γ μ X u) {ρ : Measure WhiteData} {K : Laws WhiteData}
    [IsMarkovKernel K] {f : Reader WhiteData}
    (hf : RepresentsFamily (WhiteLaw.{0} b.regular γ) ρ K f) (r : ℝ≥0)
    {S : Set State} (hS : S.Countable) :
    ∀ᵐ w ∂P, X r w ∈ S → ∀ t, X (r+t) w = (f (X r w,futureWhite W r w)).val t := by
  have h := white_random_atom (white_evolution (b:=b) x r) hf
  filter_upwards [(ae_ball_iff hS).mpr (fun ν _ => h ν),white_record_shift W r] with w hw he hm t
  rw [← he]
  exact hw (X r w) hm rfl t

theorem marked_restart_on {D : MarkedPRM δ P F} {b : Fixed δ.val}
    (x : MarkedPath D b.scheme γ μ X u) {ρ : Measure MarkedData} {K : Laws MarkedData}
    [IsMarkovKernel K] {f : Reader MarkedData}
    (hf : RepresentsFamily (MarkedLaw.{0} (α:=δ) b.regular γ) ρ K f) (r : ℝ≥0)
    {S : Set State} (hS : S.Countable) :
    ∀ᵐ w ∂P, X r w ∈ S → ∀ t, X (r+t) w = (f (X r w,futureArray D r w)).val t := by
  have h := marked_random_atom (marked_evolution (b:=b) x r) hf
  filter_upwards [(ae_ball_iff hS).mpr (fun ν _ => h ν),marked_record_shift D r] with w hw he hm t
  rw [← he]
  exact hw (X r w) hm rfl t

end Unified.Local16.Strong
