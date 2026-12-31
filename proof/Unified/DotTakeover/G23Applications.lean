import Unified.DotTakeover.G23Fields
import Unified.DotTakeover.G23FM
import Mathlib.Topology.Metrizable.Basic

noncomputable section
namespace G23
open MeasureTheory Set Filter Topology
open scoped ENNReal
set_option maxHeartbeats 380000

variable {γ : ℝ} {q p : ℝ≥0∞} [Fact (1 ≤ q)] [Fact (1 ≤ p)]

/-- Literal coefficient domain from the tight-error statement. -/
structure Height (γ : ℝ) where
  b : ℝ → {r : ℝ // 0 ≤ r} → ℝ
  borel : Measurable (Function.uncurry b)
  zero : ∀ y, b y ⟨0,le_rfl⟩ = 0
  holder : ∀ y r t, |b y r - b y t| ≤ |r.val-t.val|^γ

def Height.extend (a : Height γ) : Coeff γ where
  val y r := a.b y ⟨max r 0,le_max_right _ _⟩
  meas := by
    let h : ℝ × ℝ → {r : ℝ // 0 ≤ r} :=
      fun z => ⟨max (max z.2 0) 0,le_max_right _ _⟩
    have hm : Measurable h :=
      ((measurable_snd.max measurable_const).max measurable_const).subtype_mk
    exact a.borel.comp (measurable_fst.prodMk hm)
  zero y := by simpa only [max_self] using a.zero y
  holder y r t hr ht := by
    simpa only [max_eq_left hr,max_eq_left ht] using a.holder y ⟨r,hr⟩ ⟨t,ht⟩

def slab (T : ℝ) : Measure (ℝ × ℝ) := volume.restrict {z | z.1 ∈ Ioo 0 T}

theorem tight_on_slab (T : ℝ) (_hT : 0 < T) (c : ℕ → Height γ) (b : Height γ)
    (pt : ∀ y r, Tendsto (fun n => (c n).b y r) atTop (𝓝 (b.b y r)))
    (hg : 0 < γ) (eq : q = p * ENNReal.ofReal γ) (hp : p ≠ ∞)
    [MeasurableSpace (Lp ℝ q (slab T))]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
    (V : ∀ n, Ω n → Lp ℝ q (slab T)) (hv : ∀ n, AEMeasurable (V n) (P n))
    (tight : IsTightMeasureSet (Set.range (fun n => (P n).map (V n))))
    {ε : ℝ} (he : 0 < ε) :
    Tendsto (fun n => P n {ω | ε < ‖(c n).extend.lift hg eq measurable_snd (V n ω) -
      b.extend.lift hg eq measurable_snd (V n ω)‖}) atTop (𝓝 0) :=
  Coeff.tight_coefficient_error (fun n => (c n).extend) b.extend
    (fun y r _ => pt y ⟨max r 0,le_max_right _ _⟩) hg eq hp measurable_snd P V hv tight he

namespace Fields
theorem observed_outer (m : ℕ) : HasOuterApproxClosed (Observed slabs m) := by
  have : TopologicalSpace.PseudoMetrizableSpace (E slabs) :=
    TopologicalSpace.PseudoMetrizableSpace.subtype
      {u : ∀ T, Lp ℝ 1 (slabs T) × Lp ℝ 2 (slabs T) |
        ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ ∀ T, ⇑(u T).1 =ᵐ[slabs T] f ∧ ⇑(u T).2 =ᵐ[slabs T] f}
  have : TopologicalSpace.PseudoMetrizableSpace (Fin m → E slabs) :=
    TopologicalSpace.pseudoMetrizableSpace_pi
  have : TopologicalSpace.PseudoMetrizableSpace (ℕ → ℝ) := by infer_instance
  have : TopologicalSpace.PseudoMetrizableSpace (Observed slabs m) :=
    TopologicalSpace.pseudoMetrizableSpace_prod
  infer_instance

attribute [local instance] observed_outer

variable {m : ℕ}
  [MeasurableSpace (Observed slabs m)] [BorelSpace (Observed slabs m)]
  [MeasurableSpace (Extended slabs m p)] [BorelSpace (Extended slabs m p)]
  {ν : ℕ → ProbabilityMeasure (Observed slabs m)} {π : ProbabilityMeasure (Observed slabs m)}
  (lo : 1 ≤ q.toReal) (hi : q.toReal ≤ 2) (qt : q ≠ ∞)
  (hg : 0 < γ) (hg' : γ ≤ 1) (eq : q = p * ENNReal.ofReal γ) (hp : p ≠ ∞)
  (law : Tendsto ν atTop (𝓝 π))

include hp law in
theorem fixed_fields {ξ : ℝ} (hξ : 0 < ξ) {A : Set ℝ} (ha : MeasurableSet A) :
    Tendsto (fun n => (ν n).map (appendField lo hi qt hg eq measurable_snd
      (regular hg hg' hξ.le ha))) atTop
      (𝓝 (π.map (appendField lo hi qt hg eq measurable_snd (regular hg hg' hξ.le ha)))) :=
  coefficient_field_convergence lo hi qt hg eq measurable_snd hp
    (fun _ => regular hg hg' hξ.le ha) (regular hg hg' hξ.le ha)
    (fun _ _ _ => tendsto_const_nhds) law

include hp law in
theorem exhausting_fields {ξ : ℕ → ℝ} (hξ : ∀ n, 0 < ξ n) (h0 : Tendsto ξ atTop (𝓝 0))
    {A : ℕ → Set ℝ} (ha : ∀ n, MeasurableSet (A n))
    (ex : ∀ R : ℝ, 0 < R → ∀ᶠ n in atTop, Icc (-R) R ⊆ A n) :
    Tendsto (fun n => (ν n).map (appendField lo hi qt hg eq measurable_snd
      (regular hg hg' (hξ n).le (ha n)))) atTop
      (𝓝 (π.map (appendField lo hi qt hg eq measurable_snd (power hg hg')))) :=
  coefficient_field_convergence lo hi qt hg eq measurable_snd hp _ _
    (regular_limit hg hg' (fun n => (hξ n).le) h0 ha ex) law

#print axioms observed_outer
#print axioms fixed_fields
#print axioms exhausting_fields
end Fields
namespace BorelLaws
open ProbabilityTheory

theorem kernel_of_tests {Z X : Type*} [MeasurableSpace Z] [StandardBorelSpace Z]
    [MeasurableSpace X]
    (Q : FiniteMeasure ℝ → Measure X) [∀ a, IsProbabilityMeasure (Q a)]
    (solution : FiniteMeasure ℝ → Measure X → Prop)
    (unique : ∀ a ν, solution a ν → ν = Q a)
    (start : Z → FiniteMeasure ℝ) (hstart : Measurable start)
    (test : ℕ → Set Z) (htest : ∀ i, MeasurableSet (test i))
    (readout : Z → Measure X) (hread : Measurable readout)
    (sound : ∀ z, (∀ i, z ∈ test i) → solution (start z) (readout z))
    (full : ∀ a, ∃ z, start z = a ∧ ∀ i, z ∈ test i) :
    ∃ K : Kernel (FiniteMeasure ℝ) X, IsMarkovKernel K ∧ ∀ a, K a = Q a := by
  have := separated
  exact (fixed_coefficient_borel_laws Q solution unique start hstart test htest
    readout hread sound full).2

#print axioms kernel_of_tests
end BorelLaws
#print axioms tight_on_slab
end G23
