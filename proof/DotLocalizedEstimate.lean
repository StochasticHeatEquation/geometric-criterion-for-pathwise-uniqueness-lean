import DotLocalizedEndpoint

/-! Localized increments from relative short-time and weighted heat estimates. -/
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

variable {E : Type} [MeasurableSpace E] {ρ : Measure E} [IsProbabilityMeasure ρ]
  {f : Reader E}

structure Mesh where
  B : ℕ → Set ℝ
  rem : ℕ → ℝ≥0
  wait : ℕ → ℝ≥0
  split : ∀ j, rem j = wait j + rem (j+1)
  borel : ∀ j, MeasurableSet (B j)
  K : ℕ → ℝ
  q : ℕ → ℝ
  τ : ℝ
  r : ℝ
  hτ : 0 ≤ τ
  hr : 0 ≤ r
  half : r ≤ 1/2
  hk : ∀ j, 0 ≤ K j
  rate : ∀ j, K j * q j ≤ τ * r^(j+1)

/-- Intermediate starts can have arbitrarily large mass. The only
mass restriction belongs to the original chord. -/
structure Controls (ρ : Measure E) (f : Reader E) (a : Mesh) (i o e : Test)
    (A δ : ℝ) (J : ℕ) : Prop where
  short : ∀ j, j < J → Short ρ f (a.rem (j+1)) (whole i o e) (a.K j) δ
  far : ∀ j, j < J → ∀ y : Located (a.B j),
    Assoc ρ f (a.wait j) y.p (amount (a.B (j+1))ᶜ) (a.q j * amount univ y.p)
  total : ∀ j, j < J → ∀ y : Located (a.B j),
    Assoc ρ f (a.wait j) y.p (amount univ) (amount univ y.p)
  last : ∀ y : Located (a.B J),
    Assoc ρ f (a.rem J) y.p (inc o) (1/(8*A) * amount univ y.p)

structure StartBounds (ρ : Measure E) (f : Reader E) (s : ℝ≥0) (i o e : Test)
    (p : States) (u : State) (A m : ℝ) : Prop where
  pen : Assoc ρ f s p (inc e) (1/(8*A) * amount univ p)
  lower : m ≤ lap ρ f s (whole i o e) p.1
  upper : lap ρ f s (whole i o e) u ≤ lap ρ f s (whole i o e) p.1 / 2
  chord : lap ρ f s (whole i o e) p.2 ≤
    (1-amount univ p/A)*lap ρ f s (whole i o e) p.1 +
      (amount univ p/A)*lap ρ f s (whole i o e) u

theorem Flow.bound (h : Flow ρ f) {a : Mesh} {i o e : Test} {A m δ : ℝ}
    {J : ℕ} (x : Located (a.B 0)) {u : State}
    (ha : 0 < A) (hd : 0 ≤ δ) (small : 2*a.τ*a.r ≤ 1/(8*A))
    (hc : Controls ρ f a i o e A δ J)
    (hs : StartBounds ρ f (a.rem 0) i o e x.p u A m) :
    m*(1/(8*A))*amount univ x.p - (J:ℝ)*δ ≤
      valAt ρ f (a.rem 0) (payment (whole i o e) i) x.p := by
  let g := whole i o e
  let N := fun (j : ℕ) (y : Located (a.B j)) => h.node (a.rem j) g o y
  refine localized_conditional (I:=fun j => Located (a.B j)) N J x
    (Fz:=lap ρ f (a.rem 0) g x.p.2) (FA:=lap ρ f (a.rem 0) g u)
    (penalty:=1/(8*A) * (lap ρ f (a.rem 0) g x.p.1 * amount univ x.p))
    a.hτ a.hr a.half ha hd small ?_ ?_ hs.lower
    (h.lap_bounds (a.rem 0) g x.p.1).2 hs.upper hs.chord
    (h.decomp i o e x.ord hs.pen) le_rfl
  · intro j hj y
    exact h.buildCut (outer_subtest i o e) (a.borel (j+1)) y (a.split j)
      (a.hk j) (a.rate j) (hc.short j hj) (hc.far j hj y) (hc.total j hj y)
  · intro y
    exact h.finalLayer g o y.ord (hc.last y)

/-- A single regularization threshold suffices on every finite family.
The depth may vary with the family member. The leading constant is fixed
before the family, and no lower bound on the increment mass is needed. -/
theorem finite_uniform {I U : Type*} {l : Filter I} {m A : ℝ}
    (ha : 0 < A) (S : Set U) (hs : S.Finite)
    (a : U → Mesh) (i o e : U → Test) (J : U → ℕ)
    (small : ∀ t ∈ S, 2*(a t).τ*(a t).r ≤ 1/(8*A))
    {ρ : I → Measure E} [∀ n, IsProbabilityMeasure (ρ n)] {f : I → Reader E}
    (flow : ∀ n, Flow (ρ n) (f n))
    (allowed : U → States → Prop)
    (hc : ∀ t ∈ S, ∀ δ : ℝ, 0 < δ → ∀ᶠ n in l,
      Controls (ρ n) (f n) (a t) (i t) (o t) (e t) A δ (J t))
    (hb : ∀ t ∈ S, ∀ᶠ n in l, ∀ x : Located ((a t).B 0),
      allowed t x.p → ∃ u, StartBounds (ρ n) (f n) ((a t).rem 0)
        (i t) (o t) (e t) x.p u A m) :
    ∀ d : ℝ, 0 < d → ∀ᶠ n in l, ∀ t ∈ S, ∀ x : Located ((a t).B 0),
      allowed t x.p → m*(1/(8*A))*amount univ x.p - d ≤
        valAt (ρ n) (f n) ((a t).rem 0)
          (payment (whole (i t) (o t) (e t)) (i t)) x.p := by
  intro d hd
  apply (Filter.eventually_all_finite hs).mpr
  intro t ht
  let δ := d / ((J t : ℝ)+1)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have err : (J t:ℝ)*δ ≤ d := by
    calc
      _ ≤ ((J t:ℝ)+1)*δ := mul_le_mul_of_nonneg_right (by linarith) hδ.le
      _ = d := by dsimp [δ]; field_simp
  filter_upwards [hc t ht δ hδ,hb t ht] with n cn bn
  intro x hx
  obtain ⟨u,hu⟩ := bn x hx
  exact (sub_le_sub_left err _).trans ((flow n).bound x ha hδ.le (small t ht) cn hu)

end DotIntegrals.Localized
end
