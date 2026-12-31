import TransportPairs

/- Weak convergence of the one-state law suffices. No joint law of
different centres or of the resampled fields is an input. -/
open MeasureTheory Set Filter TopologicalSpace Unified SheTheorem
open scoped Topology NNReal ENNReal BoundedContinuousFunction
namespace CriticalGeometry

local notation "FM" => FiniteMeasure ℝ
local notation "Code" => (ℕ → ℝ)
local notation "Pair" => (FM × FM)
local notation "Codes" => (Code × Code)

noncomputable def stateLimit (A : ℕ → ProbabilityMeasure FM) (B : ProbabilityMeasure FM) : Prop :=
  ∀ f : FM →ᵇ ℝ, Measurable f →
    Tendsto (fun n => ∫ z, f z ∂(A n : Measure FM)) atTop (𝓝 (∫ z, f z ∂(B : Measure FM)))

noncomputable def regularLaw (B : ProbabilityMeasure FM) : Prop :=
  ∀ᵐ ν ∂(B : Measure FM), ν ∈ Shift.regularMeasures

theorem trialContinuous : Continuous trial :=
  continuous_pi fun i => FiniteMeasure.continuous_integral_of_continuous_of_norm_le
    _ (testHeatCont (denseSeq C(ℝ,ℝ) i)) (testHeatBound _)

theorem focusCont (r k x : ℝ) : Continuous (focus r k x) := by
  let a := (r^(-k-1/2)).toNNReal
  have h : Continuous (fun z => (z-x)/Real.sqrt r) := by fun_prop
  exact (continuous_const (y:=a)).smul (FiniteMeasure.continuous_map h)

theorem stateMapLimit {A : ℕ → ProbabilityMeasure FM} {B : ProbabilityMeasure FM}
    (h : stateLimit A B) {G : FM → Codes} (m : Measurable G) (c : Continuous G) :
    Tendsto (fun n => (A n).map G) atTop (𝓝 (B.map G)) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  let g : FM →ᵇ ℝ := f.compContinuous (⟨G,c⟩ : C(FM,Codes))
  have eq (P : ProbabilityMeasure FM) :
      (∫ z, f z ∂(P.map G : Measure Codes)) = ∫ z, g z ∂(P : Measure FM) := by
    rw [ProbabilityMeasure.toMeasure_map,integral_map m.aemeasurable f.continuous.aestronglyMeasurable]
    rfl
  simp_rw [eq]
  exact h g (f.continuous.measurable.comp m)

theorem pairMeas (r k x y : ℝ) : Measurable (pairAt r k x y) :=
  (focusMeas r k x).prodMk (focusMeas r k y)

theorem trialConvergence {A : ℕ → ProbabilityMeasure FM} {B : ProbabilityMeasure FM}
    (h : stateLimit A B) (r k x y : ℝ) :
    Tendsto (fun n => trialLaw ((A n).map (pairAt r k x y))) atTop
      (𝓝 (trialLaw (B.map (pairAt r k x y)))) := by
  have e (P : ProbabilityMeasure FM) :
      trialLaw (P.map (pairAt r k x y)) = P.map (trialPair ∘ pairAt r k x y) :=
    Subtype.ext (Measure.map_map trialPairMeas (pairMeas r k x y))
  simp_rw [e]
  exact stateMapLimit h (trialPairMeas.comp (pairMeas _ _ _ _))
    ((trialContinuous.prodMap trialContinuous).comp ((focusCont r k x).prodMk (focusCont r k y)))

theorem jointRegular {B : ProbabilityMeasure FM} (g : regularLaw B) {r : ℝ}
    (hr : 0 < r) (k x y : ℝ) : regularJoint (B.map (pairAt r k x y)) := by
  refine (ae_map_iff (pairMeas r k x y).aemeasurable
    (Shift.measurable_regularMeasures.prod Shift.measurable_regularMeasures)).mpr ?_
  exact g.mono fun ν h => ⟨regularFocus h hr k x,regularFocus h hr k y⟩

theorem pairCriterion (P : ProbabilityMeasure FM) (r k x y d e : ℝ) :
    replacements (P : Measure FM) r k x y d e ↔ fullCoupling (P.map (pairAt r k x y)) d e := by
  have eq : ((P : Measure FM).map (pairAt r k x y)).fst =
      (P : Measure FM).map (focus r k x) :=
    Measure.fst_map_prodMk (focusMeas r k x) (focusMeas r k y)
  have eq' : ((P : Measure FM).map (pairAt r k x y)).snd =
      (P : Measure FM).map (focus r k y) :=
    Measure.snd_map_prodMk (focusMeas r k x) (focusMeas r k y)
  constructor
  · rintro ⟨Q,q,l,u,a,b⟩
    rw [← eq,← eq'] at u
    exact ⟨⟨Q,q⟩,⟨l,u⟩,a,b⟩
  rintro ⟨Q,⟨l,u⟩,a,b⟩
  rw [ProbabilityMeasure.toMeasure_map,eq,eq'] at u
  exact ⟨Q,inferInstance,l,u,a,b⟩

theorem replacementLimit {A : ℕ → ProbabilityMeasure FM} {B : ProbabilityMeasure FM}
    (h : stateLimit A B) (gb : regularLaw B) {r k x y d e : ℝ}
    (hr : 0 < r) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hA : ∀ᶠ n in atTop, regularLaw (A n) ∧ replacements (A n : Measure FM) r k x y d e) :
    replacements (B : Measure FM) r k x y d e := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hA
  have f (n : ℕ) := hN (n+N) (Nat.le_add_left N n)
  have t := (trialConvergence h r k x y).comp (tendsto_add_atTop_nat N)
  apply (pairCriterion B r k x y d e).mpr
  exact fullLimit (A:=fun n => (A (n+N)).map (pairAt r k x y))
    (fun n => jointRegular (f n).1 hr k x y) (jointRegular gb hr k x y) hd he t
    (fun n => (pairCriterion _ _ _ _ _ _ _).mp (f n).2)

end CriticalGeometry
