import State8
import SpaceIBP8
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
open Unified.Theory08
variable (P : Gen.Par)

variable {X : Type*} [MeasurableSpace X]
-- The index space carries the four coordinates (outcome,s,h,x). Clock data factor through outcome.
structure Window (X : Type*) where
  s : X → ℝ
  h : X → ℝ
  x : X → ℝ
  T : ℝ
  hT : 0 ≤ T
  Z : X → ℝ → ℝ
  mass : X → ℝ → ℝ
  Aj : X → ℝ → ℝ
  A₂ : X → ℝ → ℝ
  path : X → ℝ → State

namespace Window
variable (W : Window X)
def τ (i : ℕ) (u : X) := commonClock W.T (W.Z u) (W.mass u) (W.Aj u) (W.A₂ u) i
def active (i : ℕ) := {u | W.s u < W.τ i u}
def now (u : X) := W.path u (W.s u)
def stopped (i : ℕ) (u : X) := W.path u (min (W.s u) (W.τ i u))

def Ending (u : X) : Prop :=
  W.s u < W.T ∧ ∃ L : ℝ, Tendsto (fun i => W.τ i u) atTop (𝓝 L) ∧
    (L = W.T ∨ ∀ t ∈ Icc L W.T, (W.path u t).z = 0) ∧
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ (W.path u L).z ∧
      Tendsto (fun t => (W.path u t).z) (𝓝[<] L) (𝓝 l)

theorem alternative (u : X) (he : W.Ending u) :
    (∀ᶠ i in atTop, u ∈ W.active i ∧ W.stopped i u = W.now u) ∨
      ((W.now u).z = 0 ∧ Tendsto (fun i => (W.stopped i u).z) atTop (𝓝 0)) := by
  obtain ⟨hs,L,ht,hA,hl⟩ := he
  have hm : Monotone (fun i => W.τ i u) := clock_mono W.hT _ _ _ _
  have hb (m : ℕ) : W.τ m u ≤ L :=
    le_of_tendsto_of_tendsto tendsto_const_nhds ht
      ((eventually_ge_atTop m).mono (fun i hi => hm hi))
  exact stop_alt (W.path u) (fun i => W.τ i u) hs ht hb hA hl

theorem readable_weak (P : Gen.Par) (A : Suite) (i : ℕ)
    (q : Readable W.now) (r : Readable (W.stopped i)) (hs : Measurable W.s)
    (ht : Measurable (W.τ i)) {a b c : X → ℝ}
    (ha : Measurable a) (hb : Measurable b) (hc : Measurable c) :
    Measurable (fun u => P.weak A (W.now u) (W.stopped i u)
      ((W.active i).indicator a u) (b u) ((W.active i).indicator c u)) := by
  have hE : MeasurableSet (W.active i) := measurableSet_lt hs ht
  obtain ⟨hψ,_,hF⟩ := P.tests_meas A _ q
  have hB := (P.tests_meas A _ r).2.1
  exact (((ha.indicator hE).mul hψ).add (hb.mul hB)).add ((hc.indicator hE).mul hF)

-- An actual density only has to identify the state off the absorbed set, almost everywhere.
theorem regular_now (P : Gen.Par) (u : X) (ρ : ℝ → ℝ)
    (hh : 0 < W.h u)
    (hX : W.now u = P.stateAt (ac ρ) (W.h u) (W.x u) hh)
    (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y) (hi : Integrable ρ)
    (hi2 : Integrable (fun y => ρ y ^ 2)) :
    (W.now u).z = 0 ∨ (0 < W.h u ∧ Measurable ρ ∧
      (∀ y, 0 ≤ ρ y) ∧ Integrable ρ ∧ Integrable (fun y => ρ y ^ 2) ∧
      (W.now u).z = P.q1 ρ (W.x u) (W.h u) ∧
      (W.now u).n = P.law (W.h u) (W.x u) ρ) := by
  rcases eq_or_lt_of_le (W.now u).nz with e|e
  · exact Or.inl e.symm
  rw [hX] at e ⊢
  exact Or.inr ⟨hh,hr,hp,hi,hi2,rfl,P.state_ac _ _ _ hh e⟩
end Window
#print axioms Window.alternative
#print axioms Window.readable_weak
end Gen.Par