import TriHeatIndependent

open MeasureTheory Set Filter SheTheorem Unified Unified.Local16
open SHEClosed.Actual.Tight
open SHEUnified.Group19.Triangle.Slab
open Group02.RegDensity ClockRoot
open scoped NNReal ENNReal Topology Unified.Conv
noncomputable section
namespace SHEUnified.TriHeat
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a γ : ℝ} {T k : ℕ} {μ ν : FiniteMeasure ℝ} {u v : Paths.Field Ω}
    {Z : Paths.Process Ω} {d b : ClockRoot.Driver P F a}
    {N : ℝ≥0 → Ω → Conv.Space} {h : RootAux.Admissible a γ}

open SHEClosed.Actual SHEClosed.Actual.PathSpace SHEClosed.Actual.Limit
open SHEUnified.Group19.Triangle
open ProbabilityTheory TopologicalSpace
variable {V : ℕ → Paths.Field Ω} {Q : Measure (Ω × Space)} [IsProbabilityMeasure Q]

open Unified.Stable SHEUnified.Group19
open scoped Range

variable {Q₀ : Measure (Twice P × Space)} [IsProbabilityMeasure Q₀]
    {V₀ : ℕ → Paths.Field (Twice P)} {φ : ℕ → ℕ}


open scoped BoundedContinuousFunction
variable {Y : ℕ → Ω → Space}
    {f₀ : Paths.Field (Twice P)} {A B : Twice P → ArrayR}

variable {Δ : Type*} [n : MeasurableSpace Δ] [StandardBorelSpace Δ]
    {R : Twice P → Δ} {κ : Kernel Ω (Space × Δ)} [IsMarkovKernel κ]

open Group17.StableArray
variable {Λ : Type*} [l : MeasurableSpace Λ] {M : Measure Λ} [IsProbabilityMeasure M]
    {G : Filtration ℝ≥0 l} [G.IsRightContinuous] [G.IsComplete M] {p : Λ → Ω}
    {δ : Stable.Index}

omit [F.IsComplete P] [F.IsRightContinuous] [G.IsComplete M] [G.IsRightContinuous] in
theorem white_read_copy {W : WhiteNoise P F} {B : WhiteNoise M G}
    (h : ∀ C, B.value C = W.value C ∘ p) : whiteRead B = whiteRead W ∘ p := by
  funext ω
  apply Prod.ext
  · change Limit.white B ω = Limit.white W (p ω)
    funext i
    unfold Limit.white coordinates
    cases hd : Encodable.decode (α:=ℕ × Node) i with
    | none => rfl
    | some e =>
      rcases e with ⟨j,c⟩
      simp only [h,Function.comp_apply]
  · change (fun i => Real.sqrt 2 * B.value (Couple.whiteRect i) ω) =
      fun i => Real.sqrt 2 * W.value (Couple.whiteRect i) (p ω)
    simp only [h,Function.comp_apply]

theorem stable_array_copy {D : MarkedPRM δ P F} {B : MarkedPRM δ M G}
    (r : Inclusion.Retains P F M G p) (h : B.N = D.N ∘ p) :
    Limit.stable B =ᵐ[M] Limit.stable D ∘ p := by
  have one (j : ℕ) (c : Node) (hc : 2 ≤ c.1) :
      ∀ᵐ ω ∂M, Limit.stable B ω (address j c) = Limit.stable D (p ω) (address j c) := by
    obtain ⟨I,hi,ei⟩ := stable_record B j c hc
    obtain ⟨J,hj,ej⟩ := stable_record D j c hc
    have hj' := r.compensated h hj
    filter_upwards [ei,r.law.quasiMeasurePreserving.ae ej,hi.unique hj'] with ω a b e
    exact a.symm.trans ((e _).trans b)
  have each (i : ℕ) : ∀ᵐ ω ∂M, Limit.stable B ω i = Limit.stable D (p ω) i := by
    cases hd : Encodable.decode (α:=ℕ × Node) i with
    | none =>
      filter_upwards with ω
      simp only [Limit.stable,coordinates,hd]
    | some e =>
      rcases e with ⟨j,c⟩
      by_cases hc : 2 ≤ c.1
      · filter_upwards [one j c hc] with ω hw
        simpa only [Limit.stable,coordinates,address,Encodable.encodek,hd] using hw
      · filter_upwards with ω
        simp only [Limit.stable,coordinates,hd,ite_eq_right hc]
  filter_upwards [ae_all_iff.mpr each] with ω hω
  exact funext hω

omit [F.IsRightContinuous] in
theorem box_copy {D : MarkedPRM δ P F} {B : MarkedPRM δ M G}
    (r : Inclusion.Retains P F M G p) (h : B.N = D.N ∘ p) (s t : ℝ≥0) (x y : ℝ) :
    boxValue B s t x y =ᵐ[M] boxValue D s t x y ∘ p := by
  have hi := (exists_box B s t x y).choose_spec
  have hj := r.compensated h (exists_box D s t x y).choose_spec
  filter_upwards [hi.unique hj] with ω hw
  exact hw t

theorem marked_read_copy {D : MarkedPRM δ P F} {B : MarkedPRM δ M G}
    (r : Inclusion.Retains P F M G p) (h : B.N = D.N ∘ p)
    (c : ∀ C, B.count C = D.count C ∘ p) :
    markedRead B =ᵐ[M] markedRead D ∘ p := by
  have each (i : Sheet .all) := box_copy r h (startQ i.1) (stopQ i.1) i.1.2.1 i.1.2.2
  filter_upwards [stable_array_copy r h,ae_all_iff.mpr each] with ω hs he
  refine Prod.ext hs (Prod.ext (funext he) ?_)
  change countArray B .all ω = countArray D .all (p ω)
  funext i
  simp only [countArray,c,Function.comp_apply]


end SHEUnified.TriHeat
end
