import STV8Pull

/-! Restriction to the selected cut and its actual image. Two one-sided
bounds of size one and the two inverse identities imply equality of laws.
No normalization is made, even if the cut is null. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.Success.V8 (pullMass transported_edits)
open Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Sign
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 220000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {H a A h K q k b ε : ℝ} {J : ℕ}
    {t r v : ℝ≥0} {S D : Set Ω} {θ η : Ω → Ω} {Z : ℝ≥0 → Ω → ℝ}

structure Chart (P : Measure Ω) (F : Filtration ℝ≥0 m) (t : ℝ≥0)
    (S D : Set Ω) (θ η : Ω → Ω) : Prop where
  src : MeasurableSet[F t] S
  dst : MeasurableSet[F t] D
  go : Measurable θ
  back : Measurable η
  forward : ∀ r, Measurable[F r,F r] θ
  inverse : ∀ r, Measurable[F r,F r] η
  left : ∀ᵐ w ∂P.restrict S, η (θ w) = w
  right : ∀ᵐ w ∂P.restrict D, θ (η w) = w
  law : (P.restrict D).map η = P.restrict S

variable {E : Type} {N : Ω → E}

omit [IsProbabilityMeasure P] in
theorem Chart.of_cost (e : Swap P F t N S D θ η)
    (maps : MapsTo θ S D) (rev : MapsTo η D S)
    (causal : ∀ r, Measurable[F r,F r] θ)
    (back : ∀ r, Measurable[F r,F r] η)
    (up : (P.restrict S).map θ ≤ P) (down : (P.restrict D).map η ≤ P) :
    Chart P F t S D θ η := by
  have st := F.le t _ e.forward.cut
  have dt := F.le t _ e.image
  have h : (P.restrict S).map θ ≤ P.restrict D := by
    have hit : ∀ᵐ x ∂(P.restrict S).map θ, x ∈ D := by
      apply (ae_map_iff (p:=fun x => x ∈ D) e.map.aemeasurable dt).mpr
      exact (ae_restrict_mem st).mono (fun _ hx => maps hx)
    exact (Measure.restrict_eq_self_of_ae_mem hit).symm.le.trans (Measure.restrict_mono le_rfl up)
  have g : (P.restrict D).map η ≤ P.restrict S := by
    have hit : ∀ᵐ x ∂(P.restrict D).map η, x ∈ S := by
      apply (ae_map_iff (p:=fun x => x ∈ S) e.inv.aemeasurable st).mpr
      exact (ae_restrict_mem dt).mono (fun _ hx => rev hx)
    exact (Measure.restrict_eq_self_of_ae_mem hit).symm.le.trans (Measure.restrict_mono le_rfl down)
  have lo := Measure.map_mono h e.inv
  have l : (η ∘ θ) =ᵐ[P.restrict S] id := e.left
  rw [Measure.map_map e.inv e.map,Measure.map_congr l,Measure.map_id] at lo
  exact ⟨e.forward.cut,e.image,e.map,e.inv,causal,back,e.left,e.right,le_antisymm g lo⟩

variable (c : Chart P F t S D θ η)
include c

omit [IsProbabilityMeasure P] in
theorem Chart.symm : Chart P F t D S η θ := by
  refine ⟨c.dst,c.src,c.back,c.go,c.inverse,c.forward,c.right,c.left,?_⟩
  have e : (θ ∘ η) =ᵐ[P.restrict D] id := c.right
  rw [← c.law,Measure.map_map c.go c.back,Measure.map_congr e,Measure.map_id]

omit [IsProbabilityMeasure P] in
theorem Chart.pull {p : Ω → Prop} (h : ∀ᵐ w ∂P, p w) :
    ∀ᵐ w ∂P, w ∈ D → p (η w) := by
  apply (ae_restrict_iff' (F.le _ _ c.dst)).mp
  apply ae_of_ae_map (p:=p) c.back.aemeasurable
  rw [c.law]
  exact ae_restrict_of_ae h

omit [IsProbabilityMeasure P] in
theorem Chart.integrable {f : Ω → ℝ} (hf : Integrable f P) :
    Integrable (D.indicator (fun w => f (η w))) P := by
  apply (integrable_indicator_iff (F.le _ _ c.dst)).mpr
  have h : Integrable f ((P.restrict D).map η) := by rw [c.law]; exact hf.restrict
  exact (integrable_map_measure h.aestronglyMeasurable c.back.aemeasurable).mp h

omit [IsProbabilityMeasure P] in
theorem Chart.read {f : Ω → ℝ} (hf : Measurable f) {B : Set Ω} (hb : MeasurableSet B) :
    ∫ w in B, D.indicator (fun w => f (η w)) w ∂P =
      ∫ w in θ ⁻¹' B ∩ S, f w ∂P := by
  rw [setIntegral_indicator (F.le _ _ c.dst),
      ← Measure.restrict_restrict hb,← Measure.restrict_restrict (c.go hb),
      ← c.law,Measure.restrict_map c.back (c.go hb),
      integral_map c.back.aemeasurable hf.aestronglyMeasurable]
  have eq : B =ᵐ[P.restrict D] η ⁻¹' (θ ⁻¹' B) := by
    filter_upwards [c.right] with w hw
    change (w ∈ B ↔ θ (η w) ∈ B)
    rw [hw]
  rw [Measure.restrict_congr_set eq]

theorem Chart.mart (hz : Martingale (fun u : Icc t v => Z u.val) (interval F t v) P) :
    Martingale (fun u : Icc t v => pullMass D η Z u.val) (interval F t v) P := by
  have hm (u : Icc t v) : Measurable[F u.val] (Z u.val) :=
    (hz.stronglyAdapted u).measurable
  have ha (u : Icc t v) : StronglyMeasurable[F u.val] (pullMass D η Z u.val) :=
    (((hm u).comp (c.inverse _)).indicator (F.mono u.property.1 _ c.dst)).stronglyMeasurable
  refine ⟨ha,?_⟩
  intro i j le
  refine (ae_eq_condExp_of_forall_setIntegral_eq (F.le i.val)
    (c.integrable (hz.integrable j)) (fun _ _ _ => (c.integrable (hz.integrable i)).integrableOn)
    ?_ (ha i).aestronglyMeasurable).symm
  intro B hb _
  have mb := F.le _ _ hb
  rw [c.read ((hm i).mono (F.le _) le_rfl) mb,c.read ((hm j).mono (F.le _) le_rfl) mb]
  exact hz.setIntegral_eq le ((c.forward _ hb).inter (F.mono i.property.1 _ c.src))

end DS5.RealRows.Sign
#print axioms DS5.RealRows.Sign.Chart.mart
