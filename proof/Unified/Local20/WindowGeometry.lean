import Unified.Local20.WindowActual

/-! The concrete exponent, scale sequence and quantifiers are from
24c8b2aa, CriticalGeometry.lean and LocalComparison.lean (linearInput).
The geometry Lake root is separate. The equality between the product rectangle
and the restricted slab is proved explicitly below. -/
open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace Unified.Local20.Window
variable {Ω : Type*} {G : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {τ : Ω → ℝ≥0} {h : ℝ≥0} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {a : Stable.Index} {D : Stable.MarkedPRM a P F} {γ B k x : ℝ}
    {μ ν : FiniteMeasure ℝ}

def exponent (a γ : ℝ) := (3-a)/(2*(a-a*γ))
def scale (n : ℕ) := ((402:ℝ)⁻¹)^n

theorem exponent_balance (a : Stable.Index) (hg : γ < 1) :
    exponent a.val γ * (a.val-a.val*γ) = (3-a.val)/2 := by
  have h : 0 < a.val-a.val*γ := sub_pos.mpr
    (mul_lt_of_lt_one_right (zero_lt_one.trans a.property.1) hg)
  have ha := zero_lt_one.trans a.property.1
  unfold exponent
  field_simp

theorem geometric_comparison (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v)
    (hτ : Stopped F τ) (hh : 0 < h) (x : ℝ) (hG : G ≤ hτ.measurableSpace)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a)) :
    result G hτ.measurableSpace P X Y u v a γ B (exponent a.val γ) x h τ :=
  comparison px py hτ hh x hG (exponent_balance a px.admissible.2) hB hsmall

def box := slabTime.prod ((volume : Measure ℝ).restrict (Icc (-1/2) (1/2)))

theorem box_eq : box = rectangle := by
  rw [box,rectangle_eq,neg_div]

def weightedDiff (U V : Ω → Field) (w : Ω) (z : Plane) :=
  heatKernel (4-2*z.1) z.2 * |U w z - V w z|

def linearWitness (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (U H : Ω → Field) (R : Ω → ℝ) (s t : ℝ≥0) (α A : ℝ) : Prop :=
  Integrable (Function.uncurry U) (P.prod box) ∧
  Integrable (Function.uncurry H) (P.prod box) ∧
  ∃ V : Ω → Field, Integrable (Function.uncurry V) (P.prod box) ∧
    (∀ᵐ w ∂P, Measurable (weightedDiff U V w) ∧
      Integrable (fun z => weightedDiff U V w z ^ 2) slab) ∧
    Integrable (weightedNorm U V) P ∧
    (∀ᵐ z ∂box, ∀ᵐ w ∂P, P[fun c => |V c z| | F t] w ≤ H w z) ∧
    (∀ᵐ w ∂P, P[weightedNorm U V | F s] w ≤ A * P[fun c => R c ^ (1/α) | F s] w)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem witness_iff (U H : Ω → Field) (R : Ω → ℝ) (s t : ℝ≥0) (α A : ℝ) :
    linearWitness P F U H R s t α A ↔ witness (F s) (F t) P U H R α A := by
  unfold linearWitness
  rw [box_eq]
  rfl

def linearInput (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (α γ B k : ℝ) : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∀ n, ∀ᵐ l ∂volume.restrict (Ioi (400*scale n)), ∀ᵐ x : ℝ ∂volume,
    linearWitness P F
      (height u (scale n) k (fun _ => l) x - height v (scale n) k (fun _ => l) x)
      (variationHeat (startAt (X l.toNNReal) (Y l.toNNReal) (scale n) k x))
      (rawClock u v α γ B k (scale n) (fun _ => l) x)
      (l-400*scale n).toNNReal l.toNNReal α A

theorem real_window (px : Stable.LocalSolution D γ μ X u)
    (py : Stable.LocalSolution D γ ν Y v) {l d : ℝ} (hl : 0 ≤ l) (hd : 0 < d)
    (x : ℝ) (bal : k*(a.val-a.val*γ) = (3-a.val)/2)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a)) :
    witness (F (l-400*d).toNNReal) (F l.toNNReal) P
      (height u d k (fun _ => l) x - height v d k (fun _ => l) x)
      (variationHeat (startAt (X l.toNNReal) (Y l.toNNReal) d k x))
      (rawClock u v a.val γ B k d (fun _ => l) x) a.val (errorCost (stableCost a)) := by
  have he := deterministic_comparison px py l.toNNReal (h := d.toNNReal)
    (Real.toNNReal_pos.mpr hd) x bal hB hsmall
  simpa only [result,zoom,signed,sample,Real.coe_toNNReal _ hl,Real.coe_toNNReal _ hd.le] using! he

theorem linear_input (px : Stable.LocalSolution D γ μ X u) (py : Stable.LocalSolution D γ ν Y v)
    (hB : 0 < B) (hsmall : B ≤ threshold a.val (stableCost a)) :
    linearInput P F X Y u v a.val γ B (exponent a.val γ) := by
  refine ⟨_,errorCost_pos (stableCost a),fun n => ?_⟩
  have hd : 0 < scale n := by unfold scale; positivity
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with l hl
  refine ae_of_all _ fun x => ?_
  rw [witness_iff]
  exact real_window px py ((by positivity : 0 < 400*scale n).trans hl).le
    hd x (exponent_balance a px.admissible.2) hB hsmall

end Unified.Local20.Window

#check Unified.Local20.Window.geometric_comparison
#check Unified.Local20.Window.linear_input
#print axioms Unified.Local20.Window.geometric_comparison
#print axioms Unified.Local20.Window.linear_input
