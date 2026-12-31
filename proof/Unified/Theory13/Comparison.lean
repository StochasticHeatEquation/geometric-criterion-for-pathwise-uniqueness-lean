import Unified.Theory13.Diagonal
import Unified.Theory13.Generator

open MeasureTheory Set
noncomputable section
namespace Unified.Theory13

abbrev State := ℤ → ℝ

def exponent (ξ γ α r : ℝ) := ((r + ξ) ^ γ - ξ ^ γ) ^ α
def truncated (κ : Measure ℝ) (ε r : ℝ) := ∫ z in Ici ε, remainder r z ∂κ

/-- Common heat orientation after applying heat_symmetric. -/
def action (D : Finset ℤ) (l α : ℝ) (e : State) (A : ℝ → ℝ) (x w : State) :=
  -(l * laplace D l x w) * (∑ i ∈ D, w i * heat D l x i) +
    l * laplace D l x w * ∑ i ∈ D, e i * (w i) ^ α * A (x i)

def defect (D : Finset ℤ) (l α : ℝ) (e : State) (A B : ℝ → ℝ) (x w : State) :=
  l * laplace D l x w * ∑ i ∈ D, e i * (w i) ^ α * (A (x i) - B (x i))

theorem action_sub (D : Finset ℤ) (l α : ℝ) (e : State) (A B : ℝ → ℝ) (x w : State) :
    action D l α e A x w - action D l α e B x w = defect D l α e A B x w := by
  simp only [action, defect, mul_sub, Finset.sum_sub_distrib]
  ring

variable {D : Finset ℤ} {l α ε ξ γ v : ℝ} {e x f : State} {κ : Measure ℝ}

theorem action_le (hl : 0 < l) (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hrep : ∀ r : ℝ, 0 ≤ r → Integrable (remainder r) κ ∧
      exponent ξ γ α r = ∫ z, remainder r z ∂κ)
    {w : State} (hx : ∀ i ∈ D, 0 ≤ x i) (hw : ∀ i ∈ D, 0 ≤ w i) :
    action D l α e (truncated κ ε) x w ≤ action D l α e (exponent ξ γ α) x w := by
  have hr i hi := (hrep _ (hx i hi)).1
  have h := generator_le hl he hw hk hr α
  rw [heat_symmetric D l x w] at h
  have ha : (∑ i ∈ D, e i * (w i) ^ α *
      ((∫ z in Ici ε, Real.exp (-(x i * z)) - 1 ∂κ) + x i * (∫ z in Ici ε, z ∂κ))) =
      ∑ i ∈ D, e i * (w i) ^ α * truncated κ ε (x i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [dual_site _ hk (hr i hi)]
    rfl
  have hb : (∑ i ∈ D, e i * (w i) ^ α * ∫ z, remainder (x i) z ∂κ) =
      ∑ i ∈ D, e i * (w i) ^ α * exponent ξ γ α (x i) := by
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hrep _ (hx i hi)).2]
  rw [ha,hb] at h
  exact h

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X V : ℝ → Ω → State}

/-- Use a common space, for example the product of the two independent laws. -/
def expected (P : Measure Ω) (X V : ℝ → Ω → State) (g : State → State → ℝ) (p : ℝ × ℝ) :=
  ∫ ω, g (X p.1 ω) (V p.2 ω) ∂P

/-- Inputs still required from the two stochastic evolutions.
The two increment equations are separate, with the other time frozen. -/
structure TimeData (P : Measure Ω) (X V : ℝ → Ω → State) (v : ℝ)
    (D : Finset ℤ) (l α : ℝ) (e : State) (A B : ℝ → ℝ) : Prop where
  test : ContinuousOn (expected P X V (laplace D l)) (Icc 0 v ×ˢ Icc 0 v)
  error : ContinuousOn (expected P X V (defect D l α e A B)) (Icc 0 v ×ˢ Icc 0 v)
  forward : Increments v (expected P X V (laplace D l) ∘ Prod.swap)
    (expected P X V (action D l α e A) ∘ Prod.swap)
  dual : Increments v (expected P X V (laplace D l)) (expected P X V (action D l α e B))
  time : ∀ C, C = A ∨ C = B →
    Integrable (expected P X V (action D l α e C)) ((slab 0 v).prod (slab 0 v))
  law : ∀ C, C = A ∨ C = B → ∀ p ∈ Icc 0 v ×ˢ Icc 0 v,
    Integrable (fun ω => action D l α e C (X p.1 ω) (V p.2 ω)) P

theorem cutoff_comparison (hl : 0 < l) (hv : 0 < v)
    (he : ∀ i ∈ D, e i = 0 ∨ e i = 1)
    (hk : Integrable (fun z => z) (κ.restrict (Ici ε)))
    (hrep : ∀ r : ℝ, 0 ≤ r → Integrable (remainder r) κ ∧
      exponent ξ γ α r = ∫ z, remainder r z ∂κ)
    (hx : ∀ t ∈ Icc 0 v, ∀ᵐ ω ∂P, ∀ i ∈ D, 0 ≤ X t ω i)
    (hw : ∀ t ∈ Icc 0 v, ∀ᵐ ω ∂P, ∀ i ∈ D, 0 ≤ V t ω i)
    (hx0 : ∀ᵐ ω ∂P, X 0 ω = x) (hw0 : ∀ᵐ ω ∂P, V 0 ω = f)
    (h : TimeData P X V v D l α e (exponent ξ γ α) (truncated κ ε)) :
    (∫ ω, laplace D l (X v ω) f ∂P) - (∫ ω, laplace D l x (V v ω) ∂P) =
      (∫ t in (0 : ℝ)..v, ∫ ω, defect D l α e (exponent ξ γ α) (truncated κ ε)
        (X t ω) (V (v-t) ω) ∂P) ∧
    (∫ ω, laplace D l x (V v ω) ∂P) ≤ ∫ ω, laplace D l (X v ω) f ∂P := by
  let A := exponent ξ γ α
  let B := truncated κ ε
  have hF := h.time A (.inl rfl)
  have hG := h.time B (.inr rfl)
  have hi := h.law A (.inl rfl)
  have hj := h.law B (.inr rfl)
  have hu : (∫ ω, laplace D l (X v ω) f ∂P) = expected P X V (laplace D l) (v,0) :=
    integral_congr_ae (hw0.mono fun ω hω => congrArg (laplace D l (X v ω)) hω.symm)
  have ht : (∫ ω, laplace D l x (V v ω) ∂P) = expected P X V (laplace D l) (0,v) :=
    integral_congr_ae (hx0.mono fun ω hω =>
      congrArg (fun y => laplace D l y (V v ω)) hω.symm)
  rw [hu,ht]
  constructor
  · refine endpoint_identity hv h.test h.forward h.dual hF hG h.error ?_
    intro p hp
    unfold expected
    rw [← integral_sub (hi p hp) (hj p hp)]
    exact integral_congr_ae (ae_of_all _ fun _ => action_sub _ _ _ _ _ _ _ _)
  · refine endpoint hv h.test h.forward h.dual hF hG ?_
    intro p hp
    refine integral_mono_ae (hj p hp) (hi p hp) ?_
    filter_upwards [hx p.1 hp.1, hw p.2 hp.2] with ω h1 h2
    exact action_le hl he hk hrep h1 h2

#print axioms action_le
#print axioms cutoff_comparison
end Unified.Theory13
