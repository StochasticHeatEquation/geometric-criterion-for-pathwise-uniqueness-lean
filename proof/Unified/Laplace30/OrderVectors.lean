import Unified.Laplace30.OrderCompare
import Unified.Theory12.Matrix

/-! Literally the finite-dimensional orthant and its terminal law.
The comparison can use any measurable common realization of each marginal. -/
open MeasureTheory ProbabilityTheory Set
open Unified.Theory12 (zeroOutside)
open SHEUnified.R3 (Start)
open scoped NNReal
noncomputable section
namespace Unified.Laplace30.DualOrder.Lattice
variable {D : Finset ℤ} {l ξ α γ : ℝ} {e : Profile} {T : ℝ≥0}
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Profile → ℝ → Ω → Profile}

abbrev Vector (D : Finset ℤ) := ↥D → ℝ

def coords (D : Finset ℤ) (x : Profile) : Vector D := fun i => x i.val

theorem vector_mem {x : Vector D} (hx : 0 ≤ x) : zeroOutside D x ∈ cone D := by
  intro i hi
  rw [zeroOutside,dite_eq_left hi]
  exact hx ⟨i,hi⟩

def finiteValue (K : Vector D → Measure (Vector D)) (l : ℝ) (f x : Vector D) :=
  ∫ z, Real.exp (-l * ∑ i : ↥D, f i * z i) ∂K x

def finiteLaw (P : Measure Ω) (D : Finset ℤ) (X : Profile → ℝ → Ω → Profile)
    (T : ℝ≥0) (K : Vector D → Measure (Vector D)) : Prop :=
  ∀ x : Vector D, 0 ≤ x → P.map (fun ω => coords D (X (zeroOutside D x) T ω)) = K x

omit [IsProbabilityMeasure P] in
theorem Conditions.finite {K : Vector D → Measure (Vector D)} (f : Vector D)
    (h : Conditions D (forward P D l T X (zeroOutside D f)))
    (hm : ∀ x ∈ cone D, Measurable (X x T))
    (law : finiteLaw P D X T K) :
    ConvexOn ℝ (Ici (0 : Vector D)) (finiteValue K l f) ∧
    ∀ x y : Vector D, 0 ≤ x → 0 ≤ y →
      finiteValue K l f x * finiteValue K l f y ≤ finiteValue K l f (x+y) := by
  have eq (x : Vector D) (hx : 0 ≤ x) :
      finiteValue K l f x = forward P D l T X (zeroOutside D f) (zeroOutside D x) := by
    have m : Measurable (fun ω => coords D (X (zeroOutside D x) T ω)) :=
      measurable_pi_iff.mpr fun i =>
        (measurable_pi_apply _).comp (hm _ (vector_mem hx))
    have c : Continuous (fun z : Vector D => Real.exp (-l * ∑ i : ↥D, f i * z i)) := by fun_prop
    rw [finiteValue,← law x hx,integral_map m.aemeasurable c.measurable.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with ω
    let v := X (zeroOutside D x) T ω
    have q : ∑ i : ↥D, f i * coords D v i = ∑ i ∈ D, v i * zeroOutside D f i := by
      rw [← Finset.sum_attach D (fun i => v i * zeroOutside D f i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coords,zeroOutside,dite_eq_left i.property,mul_comm]
    rw [Theory13.laplace,neg_mul,q]
  have add (x y : Vector D) : zeroOutside D (x+y) = zeroOutside D x + zeroOutside D y := by
    funext i
    by_cases hi : i ∈ D <;> simp [zeroOutside,hi]
  have sm (a : ℝ) (x : Vector D) : zeroOutside D (a • x) = a • zeroOutside D x := by
    funext i
    by_cases hi : i ∈ D <;> simp [zeroOutside,hi]
  constructor
  · refine ⟨convex_Ici _,?_⟩
    intro x hx y hy a b ha hb he
    have hz := (convex_Ici (0 : Vector D)) hx hy ha hb he
    rw [eq _ hz,eq _ hx,eq _ hy,add,sm,sm]
    exact h.1.2 (vector_mem hx) (vector_mem hy) ha hb he
  · intro x y hx hy
    rw [eq _ hx,eq _ hy,eq _ (add_nonneg hx hy),add]
    exact h.2 _ (vector_mem hx) _ (vector_mem hy)

theorem lattice_dual_finite_law (hl : 0 < l) (hξ : 0 < ξ) (ha : 1 < α) (ha' : α ≤ 2)
    (hg : 1/α ≤ γ) (hu : γ < 1) (ht : 0 < T)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hx : Evolution P D l ξ γ α e T X)
    (K : Vector D → Measure (Vector D)) (law : finiteLaw P D X T K)
    (f : Vector D) (hf : 0 ≤ f)
    (hd : ∀ n : ℕ, DualDynkin (model (represents_kappa hξ ha ha' hg hu) hl ha e he n)
      T ⟨zeroOutside D f,vector_mem hf⟩) :
    ConvexOn ℝ (Ici (0 : Vector D)) (finiteValue K l f) ∧
    ∀ x y : Vector D, 0 ≤ x → 0 ≤ y →
      finiteValue K l f x * finiteValue K l f y ≤ finiteValue K l f (x+y) :=
  Conditions.finite f (lattice_dual_of_dynamics hl hξ ha ha' hg hu ht e he
    ⟨zeroOutside D f,vector_mem hf⟩ hx hd)
    (fun x h0 => (hx.law x h0).obs T ⟨T.coe_nonneg,le_rfl⟩) law

end Unified.Laplace30.DualOrder.Lattice
