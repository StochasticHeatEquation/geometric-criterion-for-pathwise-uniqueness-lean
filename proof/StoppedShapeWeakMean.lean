import Mean13
import Unified.DotTakeover.StoppedShapeAll

open MeasureTheory Filter Set SheTheorem TopologicalSpace
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory09

variable {Ω : Type*} [m : MeasurableSpace Ω] {F : Filtration ℝ≥0 m}
    {P : Measure Ω} {u : Paths.Field Ω} {X : Paths.Process Ω}
    {α : ℝ} {μ : FiniteMeasure ℝ} {a j : ℝ}

theorem weak_floorStop_time [F.IsRightContinuous] [F.IsComplete P]
    (h : Unified.Paths.WeakData P F α μ X u) (ha : 0 < a) (n : ℕ) :
    IsStoppingTime F (fun ω => floorStop (fun s => X s ω) a n) := by
  apply isStoppingTime_of_measurableSet_lt_of_isRightContinuous
  intro t
  let q := denseSeq ℝ≥0
  have hm : MeasurableSet[F t] (⋃ i : ℕ, ⋃ (_ : q i < t),
      {ω | anchor a (X (q i) ω) < 1/(n:ℝ)}) :=
    MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun hi =>
      F.mono hi.le _ (measurableSet_lt ((anchor_measurable ha).comp (h.adapted _))
        measurable_const)
  apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := P) hm
  filter_upwards [h.cadlag] with ω hω
  simp only [mem_ofPred_eq,mem_iUnion,floorStop_lt]
  constructor
  · rintro ⟨s,hs,hb⟩
    have hg := ((((anchor_continuous ha).tendsto _).comp
      (hω.isRightContinuous s)).eventually (gt_mem_nhds hb))
    obtain ⟨v,hv,hg'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hg
    obtain ⟨i,hi⟩ := (denseRange_denseSeq ℝ≥0).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.mpr (lt_min (show s < v from hv) hs))
    exact ⟨i,(lt_min_iff.mp hi.2).2,hg' ⟨hi.1,(lt_min_iff.mp hi.2).1⟩⟩
  · rintro ⟨i,hi,hb⟩
    exact ⟨q i,hi,hb⟩

theorem weak_shapeStop_time [F.IsRightContinuous] [F.IsComplete P]
    (h : Unified.Paths.WeakData P F α μ X u) (ha : 0 < a) (j : ℝ) (n : ℕ) (T t : ℝ≥0) :
    IsStoppingTime F (shapeStop X u a j n T t) :=
  (isStoppingTime_const _ _).min ((Clock.massStop_isStoppingTime h.adapted h.cadlag T n).min
    ((weak_floorStop_time h ha n).min (((pred_rootRate h.predictable j).isStoppingTime_energyStop n).min
      ((pred_rootRate h.predictable 2).isStoppingTime_energyStop n))))


end Unified.Theory09
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem Unified.Theory08 CertSign SHEUnified.R1
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {a j γ α : ℝ} {T : ℝ≥0} {D : PathData Ω} {μ : Measure Ω} {ν : FiniteMeasure ℝ}
set_option maxHeartbeats 480000
set_option maxRecDepth 6000

variable [IsProbabilityMeasure μ] [F.IsRightContinuous] [F.IsComplete μ]
    (path : Unified.Paths.WeakData μ F α ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a j T o)
    (ha : 0 < a) (hj : 0 ≤ j)
include path law ha hj
theorem weak_end_eq (i : ℕ) (t : ℝ≥0) :
    ∀ᵐ o ∂μ, (endTime (shapeStop X u a j (i+1) T t) t o : ℝ) = min (t:ℝ) (stop D i o) := by
  filter_upwards [law] with o ho
  have e := endTime_eq (σ := shapeStop X u a j (i+1) T t) (t := t)
    (fun _ => min_le_left ..) o
  rw [stop_eq o (realize ho ha hj).1 path.predictable hj i t] at e
  rw [WithTop.coe_injective e]
  rfl

theorem weak_gate_int (i : ℕ) (G : Ω × ℝ → ℝ)
    (hg : Integrable G (stopped μ (shapeStop X u a j (i+1) T T))) :
    Integrable (Function.uncurry (gate (stop D i) (fun s o => G (o,s)))) (ST μ D.T) := by
  let σ := shapeStop X u a j (i+1) T T
  let E := {p : Ω × ℝ | 0 < p.2 ∧ (p.2.toNNReal : WithTop ℝ≥0) ≤ σ p.1}
  have hs : IsStoppingTime F σ := weak_shapeStop_time path ha j (i+1) T T
  have hm : MeasurableSet E :=
    (measurableSet_lt (measurable_const (a := (0:ℝ))) measurable_snd).inter (cut_measurable hs)
  rw [stopped_as_restrict hs] at hg
  have h0 : Integrable (E.indicator G ∘ Prod.swap) (ST μ D.T) :=
    ((integrable_indicator_iff hm).mpr hg).swap.mono_measure
      (Measure.prod_mono Measure.restrict_le_self le_rfl)
  let U := {p : ℝ × Ω | p.1 < stop D i p.2}
  have hu : MeasurableSet U := measurableSet_lt measurable_fst ((stop_meas D i).comp measurable_snd)
  apply (h0.indicator hu).congr
  have ht : ∀ᵐ p ∂ST μ D.T, p.1 ∈ Ioc 0 D.T :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
  have hw : ∀ᵐ p ∂ST μ D.T, Realized D X u a j T p.2 :=
    Measure.quasiMeasurePreserving_snd.ae law
  filter_upwards [ht,hw] with p hp ho
  by_cases h : p.1 < stop D i p.2
  · have e : p.swap ∈ E := by
      refine ⟨hp.1,?_⟩
      dsimp only [σ,Prod.swap]
      rw [stop_eq p.2 (realize ho ha hj).1 path.predictable hj i T,WithTop.coe_le_coe,
        Real.toNNReal_le_iff_le_coe]
      exact le_min (hp.2.trans_eq ho.horizon) h.le
    rw [indicator_of_mem (show p ∈ U from h),Function.comp_apply,indicator_of_mem e]
    exact (if_pos h).symm
  · rw [indicator_of_notMem (show p ∉ U from h)]
    exact (if_neg h).symm

end Gen.Par.Physical
open MeasureTheory Set Filter ProbabilityTheory Unified.Theory09 SheTheorem
open scoped NNReal ENNReal Topology
noncomputable section
namespace Gen.Par.Physical
open Unified.DotTakeover.StoppedShapeAll
open Unified.DotTakeover.ShapeTransform
open Unified.NGL

variable {Ω : Type} [M : MeasurableSpace Ω] {F : Filtration ℝ≥0 M}
    {X : Unified.Paths.Process Ω} {u : Unified.Paths.Field Ω}
    {γ : ℝ} {a : ℝ} {T : ℝ≥0} {D : PathData Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ν : FiniteMeasure ℝ}
    [F.IsRightContinuous] [F.IsComplete μ]

/-- The actual path clause of the already proved unified stochastic input;
no extra path assumption. -/
theorem branchPath (S : PowerData μ F γ ν X u) :
    Unified.Paths.WeakData μ F (alpha S) ν X u := by
  cases S with
  | gaussian W S => exact S.paths
  | stable q D S => exact S.paths

theorem branch_clock_nonneg (S : PowerData μ F γ ν X u) : 0 ≤ alpha S*γ := by
  cases S with
  | gaussian W S =>
    change 0 ≤ 2*γ
    linarith [S.admissible.1]
  | stable q D S =>
    change 0 ≤ q.val*γ
    have hq : 0 < q.val := zero_lt_one.trans q.property.1
    exact mul_nonneg hq.le ((by positivity : 0 ≤ 1/q.val).trans S.admissible.1)

/-- Actual four-test stochastic bridge to L18's existing stopped-time Mean.
The Realized event is supplied by L18's physical process construction,
not an additional premise on the original shape generator. The strictly
active L18 gate uses the already-proved end_eq and gate_int, so no atom at
a stopping time is discarded from terminal values. -/
theorem unified_mean
    (S : PowerData μ F γ ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a (alpha S*γ) T o)
    (ha : 0 < a) (i : ℕ) {h c x₀ β : ℝ} (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/Real.sqrt 6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (p : Polynomial ℝ) (r : Fin 4) :
    Mean μ D i
      (fun t o => value (Bsharp x₀ β p) r c h k x (X t.toNNReal o))
      (fun t o => Unified.DotTakeover.StoppedShapeAll.generator S x₀ β p r c h k x (o,t)) := by
  let V := value (Bsharp x₀ β p) r c h k x
  let G := Unified.DotTakeover.StoppedShapeAll.generator S x₀ β p r c h k x
  have path := branchPath S
  have hj := branch_clock_nonneg S
  have e (t : ℝ≥0) := stopped_shape_generator S a ha (Nat.succ_pos i)
    T t hh hc k x hx hβ p r
  have rep (t : ℝ) (ht : 0 ≤ t) :
      (fun o => V (X (endTime (shapeStop X u a (alpha S*γ) (i+1) T t.toNNReal) t.toNNReal o) o))
        =ᵐ[μ] (fun o => V (X (min t (stop D i o)).toNNReal o)) := by
    filter_upwards [weak_end_eq path law ha hj i t.toNNReal] with o ho
    rw [Real.coe_toNNReal t ht] at ho
    rw [← ho,Real.toNNReal_coe]
  refine ⟨?_,fun t ht => (e t.toNNReal).1.congr (rep t ht.1.le),
    weak_gate_int path law ha hj i G (e T).2.2.1,?_⟩
  · simpa only [Real.toNNReal_zero] using (e T).2.1
  intro t ht
  have f := (e t.toNNReal).2.2.2.2
  dsimp only at f
  rw [integral_congr_ae (rep t ht.1.le)] at f
  simp only [Real.toNNReal_zero]
  refine f.trans (integral_congr_ae ?_)
  filter_upwards [weak_end_eq path law ha hj i t.toNNReal] with o ho
  rw [Real.coe_toNNReal t ht.1.le] at ho
  rw [ho]

/-- Physical Ψ and temporal Ψ-H_B use exactly the original four tests.
P0 (called w in Gen.Par) uses index 1; J uses index 2. -/
def certificatePsi (x₀ β c h k x : ℝ) (s j w : Polynomial ℝ) (ρ : FiniteMeasure ℝ) :=
  value (Bsharp x₀ β s) 0 c h k x ρ +
  value (Bsharp x₀ β j) 2 c h k x ρ +
  value (Bsharp x₀ β w) 1 c h k x ρ

def certificateTemporal (x₀ β c h k x : ℝ) (s j w b₀ : Polynomial ℝ) (ρ : FiniteMeasure ℝ) :=
  certificatePsi x₀ β c h k x s j w ρ - value (Bsharp x₀ β b₀) 3 c h k x ρ

def certificateSpace (x₀ β c h k x : ℝ) (f : Polynomial ℝ) (ρ : FiniteMeasure ℝ) :=
  value (Bsharp x₀ β f) 3 c h k x ρ

def certificateTemporalGenerator (S : PowerData μ F γ ν X u)
    (x₀ β c h k x : ℝ) (s j w b₀ : Polynomial ℝ) (q : Ω × ℝ) :=
  Unified.DotTakeover.StoppedShapeAll.generator S x₀ β s 0 c h k x q +
  Unified.DotTakeover.StoppedShapeAll.generator S x₀ β j 2 c h k x q +
  Unified.DotTakeover.StoppedShapeAll.generator S x₀ β w 1 c h k x q -
  Unified.DotTakeover.StoppedShapeAll.generator S x₀ β b₀ 3 c h k x q

private theorem integral_four {A : Type*} [MeasurableSpace A] {m : Measure A}
    {f g h k : A → ℝ} (hf : Integrable f m) (hg : Integrable g m)
    (hh : Integrable h m) (hk : Integrable k m) :
    (∫ x, f x + g x + h x - k x ∂m) =
      (∫ x, f x ∂m) + (∫ x, g x ∂m) + (∫ x, h x ∂m) - (∫ x, k x ∂m) := by
  calc
    _ = (∫ x, f x + g x + h x ∂m) - ∫ x, k x ∂m :=
      integral_sub ((hf.add hg).add hh) hk
    _ = ((∫ x, f x ∂m) + (∫ x, g x ∂m) + (∫ x, h x ∂m)) - ∫ x, k x ∂m := by
      congr 1
      calc
        _ = (∫ x, f x + g x ∂m) + ∫ x, h x ∂m := integral_add (hf.add hg) hh
        _ = _ := congrArg (fun y : ℝ => y + ∫ x, h x ∂m) (integral_add hf hg)

/-- Combine the four original actual tests against a single stopped measure
before taking the Fubini representation. -/
theorem unified_temporal_mean
    (S : PowerData μ F γ ν X u)
    (law : ∀ᵐ o ∂μ, Realized D X u a (alpha S*γ) T o)
    (ha : 0 < a) (i : ℕ) {h c x₀ β : ℝ} (hh : a ≤ h) (hc : 0 < c) (k x : ℝ)
    (hx : x₀ ∈ Icc (1/3:ℝ) (1/Real.sqrt 6)) (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀)))
    (s j w b₀ : Polynomial ℝ) :
    Mean μ D i
      (fun t o => certificateTemporal x₀ β c h k x s j w b₀ (X t.toNNReal o))
      (fun t o => certificateTemporalGenerator S x₀ β c h k x s j w b₀ (o,t)) := by
  let V (p : Polynomial ℝ) (r : Fin 4) := value (Bsharp x₀ β p) r c h k x
  let G (p : Polynomial ℝ) (r : Fin 4) := Unified.DotTakeover.StoppedShapeAll.generator S x₀ β p r c h k x
  let Vc := certificateTemporal x₀ β c h k x s j w b₀
  let Gc := certificateTemporalGenerator S x₀ β c h k x s j w b₀
  have path := branchPath S
  have hj := branch_clock_nonneg S
  let σ (t : ℝ≥0) := shapeStop X u a (alpha S*γ) (i+1) T t
  have e (t : ℝ≥0) (p : Polynomial ℝ) (r : Fin 4) :=
    stopped_shape_generator S a ha (Nat.succ_pos i) T t hh hc k x hx hβ p r
  have ig (t : ℝ≥0) : Integrable Gc (stopped μ (σ t)) := by
    exact (((e t s 0).2.2.1.add (e t j 2).2.2.1).add (e t w 1).2.2.1).sub (e t b₀ 3).2.2.1
  have iv (t : ℝ≥0) : Integrable (fun o => Vc (X (endTime (σ t) t o) o)) μ := by
    exact (((e t s 0).1.add (e t j 2).1).add (e t w 1).1).sub (e t b₀ 3).1
  have i0 : Integrable (fun o => Vc (X 0 o)) μ := by
    exact (((e T s 0).2.1.add (e T j 2).2.1).add (e T w 1).2.1).sub (e T b₀ 3).2.1
  have rep (t : ℝ) (ht : 0 ≤ t) :
      (fun o => Vc (X (endTime (σ t.toNNReal) t.toNNReal o) o))
        =ᵐ[μ] (fun o => Vc (X (min t (stop D i o)).toNNReal o)) := by
    filter_upwards [weak_end_eq path law ha hj i t.toNNReal] with o ho
    rw [Real.coe_toNNReal t ht] at ho
    rw [← ho,Real.toNNReal_coe]
  refine ⟨?_,fun t ht => (iv t.toNNReal).congr (rep t ht.1.le),
    weak_gate_int path law ha hj i Gc (ig T),?_⟩
  · simpa only [Real.toNNReal_zero] using i0
  intro t ht
  let τ := t.toNNReal
  have hσ := weak_shapeStop_time path ha (alpha S*γ) (i+1) T τ
  have hcap : ∀ o, σ τ o ≤ τ := fun _ => min_le_left _ _
  have each (p : Polynomial ℝ) (r : Fin 4) :
      (∫ o, V p r (X (endTime (σ τ) τ o) o) ∂μ) - (∫ o, V p r (X 0 o) ∂μ) =
        ∫ q, G p r q ∂stopped μ (σ τ) :=
    (e τ p r).2.2.2.2.trans (stopped_fubini hσ hcap (e τ p r).2.2.1).2
  have total :
      (∫ o, Vc (X (endTime (σ τ) τ o) o) ∂μ) - (∫ o, Vc (X 0 o) ∂μ) =
        ∫ q, Gc q ∂stopped μ (σ τ) := by
    let f (p : Polynomial ℝ) (r : Fin 4) : Ω → ℝ := fun o => V p r (X (endTime (σ τ) τ o) o)
    let f₀ (p : Polynomial ℝ) (r : Fin 4) : Ω → ℝ := fun o => V p r (X 0 o)
    change (∫ o, (f s 0 + f j 2 + f w 1 - f b₀ 3) o ∂μ) -
      (∫ o, (f₀ s 0 + f₀ j 2 + f₀ w 1 - f₀ b₀ 3) o ∂μ) =
        ∫ q, (G s 0 + G j 2 + G w 1 - G b₀ 3) q ∂stopped μ (σ τ)
    have e1 : (∫ o, (f s 0 + f j 2 + f w 1 - f b₀ 3) o ∂μ) =
        (∫ o, f s 0 o ∂μ) + (∫ o, f j 2 o ∂μ) + (∫ o, f w 1 o ∂μ) - ∫ o, f b₀ 3 o ∂μ :=
      integral_four (e τ s 0).1 (e τ j 2).1 (e τ w 1).1 (e τ b₀ 3).1
    have e2 : (∫ o, (f₀ s 0 + f₀ j 2 + f₀ w 1 - f₀ b₀ 3) o ∂μ) =
        (∫ o, f₀ s 0 o ∂μ) + (∫ o, f₀ j 2 o ∂μ) + (∫ o, f₀ w 1 o ∂μ) - ∫ o, f₀ b₀ 3 o ∂μ :=
      integral_four (e τ s 0).2.1 (e τ j 2).2.1 (e τ w 1).2.1 (e τ b₀ 3).2.1
    have e3 : (∫ q, (G s 0 + G j 2 + G w 1 - G b₀ 3) q ∂stopped μ (σ τ)) =
        (∫ q, G s 0 q ∂stopped μ (σ τ)) + (∫ q, G j 2 q ∂stopped μ (σ τ)) +
          (∫ q, G w 1 q ∂stopped μ (σ τ)) - ∫ q, G b₀ 3 q ∂stopped μ (σ τ) :=
      integral_four (e τ s 0).2.2.1 (e τ j 2).2.2.1 (e τ w 1).2.2.1 (e τ b₀ 3).2.2.1
    rw [e1,e2,e3]
    dsimp only [f,f₀]
    linarith [each s 0,each j 2,each w 1,each b₀ 3]
  have eq := total.trans (stopped_fubini hσ hcap (ig τ)).2.symm
  rw [integral_congr_ae (rep t ht.1.le)] at eq
  simp only [Real.toNNReal_zero]
  refine eq.trans (integral_congr_ae ?_)
  filter_upwards [weak_end_eq path law ha hj i τ] with o ho
  rw [Real.coe_toNNReal t ht.1.le] at ho
  rw [ho]

#print axioms branchPath
#print axioms branch_clock_nonneg
#print axioms unified_mean
#print axioms unified_temporal_mean
end Gen.Par.Physical

