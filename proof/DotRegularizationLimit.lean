import DotAttach

/-! Moving regularization, finite list of components. The sequence can
be thinned before extraction. One limiting driver and one joint filtration
support the weak equations and every finite block of terminal measures.
The mapping into the real array admits the continuous inverses in
SchemeChannels. -/
open MeasureTheory ProbabilityTheory Filter Set Topology TopologicalSpace
open Unified Unified.Local16 SheTheorem Group17.StableArray Group17.Noise
open SHEClosed.Conditional (Scheme)
open SHEClosed.Actual (LocalField)
open SHEClosed.Actual.PathSpace (path path_meas field_known display)
open SHEClosed.Actual.PathSpace.Group08
open SHEClosed.Actual.Limit (start represent_box)
open SHEClosed.Actual.Tight hiding State
open G23.Fields G23.Coefficient
open scoped NNReal ENNReal G23.Coefficient.Parameters
noncomputable section
namespace DotIntegrals.Regularization
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000
variable {m : ℕ} {a γ : ℝ} {D : Type} [MeasurableSpace D] [TopologicalSpace D]
  [BorelSpace D] [PolishSpace D]

variable {r : ℕ → Family.{u} m} {ν : ℕ → Fin m → State} {μ : Fin m → State}
    {s : ℕ → Scheme a}

theorem regularization_limit_white (ok : RootAux.Admissible 2 γ)
    {c : ℕ → Scheme 2} {b : Scheme 2} (reg : (config ok).Regime c b)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, WhiteNoise (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.WhiteEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i)) :
    TightRV (fun n => (r n).S.P) (fun n ω => (whiteSheet (W n) ω,(r n).vec ω)) ∧
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : WhiteNoise S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω) (Z : Fin m → Paths.Process S.Ω),
      StrictMono φ ∧
      (∀ i, ClockRoot.WhiteEquation B b γ (μ i) (Z i) (v i)) ∧
      TendstoInDistribution (fun n => raw (r (ψ (φ n))).v (packWhite ∘ whiteSheet (W (ψ (φ n)))))
        atTop (raw v (packWhite ∘ whiteSheet B)) (fun n => (r (ψ (φ n))).S.P) S.P ∧
      AllSlices (fun n => (r (ψ (φ n))).S.P) S.P
        (fun n => raw (r (ψ (φ n))).v (packWhite ∘ whiteSheet (W (ψ (φ n)))))
        (raw v (packWhite ∘ whiteSheet B)) (fun n => (r (ψ (φ n))).Y) Z := by
  have hi (n : ℕ) := input_white (q:=r n) ok (eq n)
  refine ⟨tight_joint (r:=r) (A:=fun n => whiteSheet (W n)) init hi
    (fun n => whiteSheet_meas (W n))
    (fun n => G23.FixedProjection.white_same (S:=(r n).S) (T:=(r 0).S) (W n) (W 0)),?_⟩
  intro ψ hψ
  obtain ⟨φ,S,B,v,hφ,hv,hl⟩ := attach_white (r:=r ∘ ψ) (c:=c ∘ ψ) (ν:=ν ∘ ψ) ok
    (fun i => (init i).comp hψ.tendsto_atTop)
    (fun n => W (ψ n)) (fun n => eq (ψ n))
  let j := ψ ∘ φ
  have hreg := regime_subsequence reg (hψ.comp hφ)
  have hn (n : ℕ) : Realized (r (j n)).S.P (r (j n)).S.ℱ
      (raw (r (j n)).v (packWhite ∘ whiteSheet (W (j n)))) (r (j n)).v :=
    Family.realized (hi (j n)) _
  obtain ⟨Z,hZ,ht⟩ := identify_white (Fn:=fun n => (r (j n)).S.ℱ)
    (Pn:=fun n => (r (j n)).S.P) (ν:=ν ∘ j) (μ:=μ)
    (X:=fun n => raw (r (j n)).v (packWhite ∘ whiteSheet (W (j n))))
    (L:=raw v (packWhite ∘ whiteSheet B)) (U:=fun n => (r (j n)).v) (V:=v)
    (Y:=fun n => (r (j n)).Y) ok hreg (fun n => W (j n)) B
    (fun _ => EventuallyEq.rfl) EventuallyEq.rfl hn hv
    (fun i => (init i).comp (hψ.comp hφ).tendsto_atTop) (fun n => eq (j n)) hl
  exact ⟨φ,S,B,v,Z,hφ,hZ,hl,ht⟩

theorem regularization_limit_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ)
    {c : ℕ → Scheme α.val} {b : Scheme α.val} (reg : (config ok).Regime c b)
    (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (W : ∀ n, Stable.MarkedPRM α (r n).S.P (r n).S.ℱ)
    (eq : ∀ n i, ClockRoot.MarkedEquation (W n) (c n) γ (ν n i) ((r n).Y i) ((r n).v i)) :
    TightRV (fun n => (r n).S.P) (fun n ω => (fullArray (W n) .all ω,(r n).vec ω)) ∧
    ∀ ψ : ℕ → ℕ, StrictMono ψ →
    ∃ (φ : ℕ → ℕ) (S : G23.JointLaw.Space.{u}) (B : Stable.MarkedPRM α S.P S.ℱ)
        (v : Fin m → Paths.Field S.Ω) (Z : Fin m → Paths.Process S.Ω),
      StrictMono φ ∧
      (∀ i, ClockRoot.MarkedEquation B b γ (μ i) (Z i) (v i)) ∧
      TendstoInDistribution (fun n => raw (r (ψ (φ n))).v (pack ∘ fullArray (W (ψ (φ n))) .all))
        atTop (raw v (pack ∘ fullArray B .all)) (fun n => (r (ψ (φ n))).S.P) S.P ∧
      AllSlices (fun n => (r (ψ (φ n))).S.P) S.P
        (fun n => raw (r (ψ (φ n))).v (pack ∘ fullArray (W (ψ (φ n))) .all))
        (raw v (pack ∘ fullArray B .all)) (fun n => (r (ψ (φ n))).Y) Z := by
  have hi (n : ℕ) := input_jump (q:=r n) ok (eq n)
  refine ⟨tight_joint (r:=r) (A:=fun n => fullArray (W n) .all) init hi
    (fun n => fullArray_meas_filtered (W n) .all)
    (fun n => G23.FixedProjection.marked_same (S:=(r n).S) (T:=(r 0).S) (W n) (W 0)),?_⟩
  intro ψ hψ
  obtain ⟨φ,S,B,v,hφ,hv,hl⟩ := attach_jump (r:=r ∘ ψ) (c:=c ∘ ψ) (ν:=ν ∘ ψ) ok
    (fun i => (init i).comp hψ.tendsto_atTop)
    (fun n => W (ψ n)) (fun n => eq (ψ n))
  let j := ψ ∘ φ
  have hreg := regime_subsequence reg (hψ.comp hφ)
  have hn (n : ℕ) : Realized (r (j n)).S.P (r (j n)).S.ℱ
      (raw (r (j n)).v (pack ∘ fullArray (W (j n)) .all)) (r (j n)).v :=
    Family.realized (hi (j n)) _
  obtain ⟨Z,hZ,ht⟩ := identify_jump (Fn:=fun n => (r (j n)).S.ℱ)
    (Pn:=fun n => (r (j n)).S.P) (ν:=ν ∘ j) (μ:=μ)
    (X:=fun n => raw (r (j n)).v (pack ∘ fullArray (W (j n)) .all))
    (L:=raw v (pack ∘ fullArray B .all)) (U:=fun n => (r (j n)).v) (V:=v)
    (Y:=fun n => (r (j n)).Y) ok hreg (fun n => W (j n)) B
    (fun _ => EventuallyEq.rfl) EventuallyEq.rfl hn hv
    (fun i => (init i).comp (hψ.comp hφ).tendsto_atTop) (fun n => eq (j n)) hl
  exact ⟨φ,S,B,v,Z,hφ,hZ,hl,ht⟩

end DotIntegrals.Regularization
end
