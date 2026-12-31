import MarkedPass

/-! The two components use their original measures. The first belongs to the actual
marked stochastic integral domain. The second uses the same strip as the line. -/
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
namespace Unified.Laplace30.DualOrder.Mesh
open Unified.Stable Theory12 Theory12.DC30
set_option maxHeartbeats 1500000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index} {N : MarkedPRM a P F}
    {S : Strip} {K : ℝ} {T : ℝ≥0} {n : ℕ}

section Average

variable {B : Type*} [MeasurableSpace B] {ν : Measure B} [IsFiniteMeasure ν]
    {f : Ω × B → ℝ}

theorem average_eq {x : Lp ℝ 2 (P.prod ν)} (h : f =ᵐ[P.prod ν] x) :
    average ν f =ᵐ[P] ⇑(driftLp (Lp.memLp x)) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h, (average_L2 (Lp.memLp x)).coeFn_toLp] with ω hw he
  exact (integral_congr_ae hw).trans he.symm

def avgLin (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure B) [IsFiniteMeasure ν] :
    Lp ℝ 2 (P.prod ν) →ₗ[ℝ] Lp ℝ 2 P where
  toFun x := driftLp (Lp.memLp x)
  map_add' x y := by
    apply Lp.ext
    filter_upwards [average_eq (Lp.coeFn_add x y).symm,
      (average_L2 (Lp.memLp x)).coeFn_toLp, (average_L2 (Lp.memLp y)).coeFn_toLp,
      Lp.coeFn_add (driftLp (Lp.memLp x)) (driftLp (Lp.memLp y)),
      ((Lp.memLp x).integrable one_le_two).prod_right_ae,
      ((Lp.memLp y).integrable one_le_two).prod_right_ae] with ω h h₁ h₂ h₃ hx hy
    simp only [driftLp,Pi.add_apply] at h h₃ ⊢
    rw [← h,h₃,h₁,h₂]
    exact integral_add hx hy
  map_smul' c x := by
    apply Lp.ext
    filter_upwards [average_eq (Lp.coeFn_smul c x).symm,
      (average_L2 (Lp.memLp x)).coeFn_toLp, Lp.coeFn_smul c (driftLp (Lp.memLp x))]
      with ω h h₁ h₂
    simp only [driftLp, RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at h h₂ ⊢
    rw [← h,h₂,h₁]
    exact integral_const_mul _ _

def avgMap (P : Measure Ω) [IsProbabilityMeasure P] (ν : Measure B) [IsFiniteMeasure ν] :
    Lp ℝ 2 (P.prod ν) →L[ℝ] Lp ℝ 2 P :=
  (avgLin P ν).mkContinuous (Real.sqrt (ν.real univ)) fun x => by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, Real.sq_sqrt measureReal_nonneg, lp_square x]
    exact average_bound (Lp.memLp x)

theorem avgMap_toLp (hi : MemLp f 2 (P.prod ν)) : avgMap P ν (hi.toLp _) = driftLp hi := by
  exact Lp.ext ((average_eq hi.coeFn_toLp.symm).symm.trans (average_L2 hi).coeFn_toLp.symm)

end Average

abbrev Coords (a : Stable.Index) (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 m) (S : Strip) :=
  (elementary a P F).topologicalClosure × Lp ℝ 2 (P.prod S.area)

def eval (N : MarkedPRM a P F) (S : Strip) (K : ℝ) : Coords a P F S →L[ℝ] Lp ℝ 2 P :=
  N.integralL2.toContinuousLinearMap.comp (ContinuousLinearMap.fst ℝ _ _) -
    high a K • (avgMap P S.area).comp (ContinuousLinearMap.snd ℝ _ _)

def Mixed (N : MarkedPRM a P F) (S : Strip) (K : ℝ)
    (X : Ω → ℝ) (f : ℝ≥0 → Ω → ℝ → ℝ) : Prop :=
  ∃ x : Coords a P F S, X =ᵐ[P] ⇑(eval N S K x) ∧
    stamped K f =ᵐ[P.prod (intensity a)] x.1.val ∧ unmarked f =ᵐ[P.prod S.area] x.2

variable {X Y : Ω → ℝ} {f g : ℝ≥0 → Ω → ℝ → ℝ}

theorem Mixed.congr (h : Mixed N S K X f) (hx : Y =ᵐ[P] X) (he : g = f) : Mixed N S K Y g := by
  obtain ⟨x,h₁,h₂,h₃⟩ := h
  subst g
  exact ⟨x,hx.trans h₁,h₂,h₃⟩

theorem Mixed.add (h : Mixed N S K X f) (h' : Mixed N S K Y g) :
    Mixed N S K (fun ω => X ω + Y ω) (fun s ω y => f s ω y + g s ω y) := by
  obtain ⟨x,h₁,h₂,h₃⟩ := h
  obtain ⟨y,k₁,k₂,k₃⟩ := h'
  refine ⟨x+y,?_,?_,(h₃.add k₃).trans (Lp.coeFn_add _ _).symm⟩
  · rw [map_add]
    exact (h₁.add k₁).trans (Lp.coeFn_add _ _).symm
  · filter_upwards [(h₂.add k₂).trans (Lp.coeFn_add _ _).symm] with z hz
    rw [stamped,add_mul]
    exact hz

theorem Mixed.scale (h : Mixed N S K X f) (c : ℝ) :
    Mixed N S K (fun ω => c * X ω) (fun s ω y => c * f s ω y) := by
  obtain ⟨x,h₁,h₂,h₃⟩ := h
  refine ⟨c • x,?_,?_,(h₃.const_smul c).trans (Lp.coeFn_smul _ _).symm⟩
  · rw [map_smul]
    exact (h₁.const_smul c).trans (Lp.coeFn_smul _ _).symm
  · filter_upwards [(h₂.const_smul c).trans (Lp.coeFn_smul _ _).symm] with z hz
    rw [stamped,mul_assoc]
    exact hz

theorem mixed_zero (N : MarkedPRM a P F) (S : Strip) (K : ℝ) :
    Mixed N S K (fun _ => 0) (fun _ _ _ => 0) := by
  refine ⟨0,?_,?_,(Lp.coeFn_zero _ _ _).symm⟩
  · rw [map_zero]; exact (Lp.coeFn_zero _ _ _).symm
  · filter_upwards [(Lp.coeFn_zero ℝ 2 (P.prod (intensity a))).symm] with z hz
    rw [stamped,zero_mul]
    exact hz

theorem mixed_sum (N : MarkedPRM a P F) (S : Strip) (K : ℝ) {ι : Type*}
    (s : Finset ι) (X : ι → Ω → ℝ) (f : ι → ℝ≥0 → Ω → ℝ → ℝ)
    (h : ∀ i, Mixed N S K (X i) (f i)) :
    Mixed N S K (fun ω => ∑ i ∈ s, X i ω) (fun t ω y => ∑ i ∈ s, f i t ω y) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact mixed_zero N S K
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i).add ih

theorem Mixed.read (h : Mixed N S K X f) (hK : 0 < K) (p : PredictableField F f)
    (i : MemLp (plain f) 2 (baseMeasure P)) : Read N S hK X f := by
  obtain ⟨x,h₁,h₂,h₃⟩ := h
  refine ⟨p,i,h₁.trans ?_⟩
  let w := stamped_L2 a hK p i
  let j := strip_L2 (strip_le S) i
  have e : x.1 = ⟨w.toLp _,(stamped_pred K p).mem_closure w⟩ :=
    Subtype.ext (Lp.ext (h₂.symm.trans w.coeFn_toLp.symm))
  have e' : x.2 = j.toLp _ := Lp.ext (h₃.symm.trans j.coeFn_toLp.symm)
  change ⇑(N.integralL2 x.1 - high a K • avgMap P S.area x.2) =ᵐ[P] _
  rw [e,e',avgMap_toLp]
  exact EventuallyEq.rfl

theorem Mixed.test (h : Mixed N S K X f) (hK : 0 < K) {b : ℝ × ℝ → ℝ} {C : ℝ}
    (hb : Measurable b) (hc : ∀ z, ‖b z‖ ≤ C) (p : PredictableField F g)
    (i : MemLp (plain g) 2 (baseMeasure P)) (e : f = whiteWeight b g) :
    X =ᵐ[P] ⇑(compensated N hK (strip_le S) hb hc p i) := by
  subst f
  obtain ⟨x,h₁,h₂,h₃⟩ := h
  let w := weight_L2 hb hc (q := fun z : Ω × Stable.Point => ((z.2.1 : ℝ),z.2.2.1))
    (by fun_prop) (stamped_L2 a hK p i)
  let j := weight_L2 hb hc project_meas (strip_L2 (strip_le S) i)
  have e : x.1 = ⟨w.toLp _,(mark_pred hb (stamped_pred K p)).mem_closure w⟩ := by
    apply Subtype.ext
    apply Lp.ext
    refine h₂.symm.trans ?_
    filter_upwards [w.coeFn_toLp.symm] with z hz
    rw [stamped,whiteWeight,mul_assoc]
    exact hz
  have e' : x.2 = j.toLp _ := Lp.ext (h₃.symm.trans j.coeFn_toLp.symm)
  refine h₁.trans ?_
  change ⇑(N.integralL2 x.1 - high a K • avgMap P S.area x.2) =ᵐ[P] _
  rw [e,e',avgMap_toLp]
  exact EventuallyEq.rfl

end Unified.Laplace30.DualOrder.Mesh
