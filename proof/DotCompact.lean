import DotObserved

/-! Joint compactness and conditional lift, with one n-dependent
coefficient scheme. The sequence may already be an arbitrary subsequence. -/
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

theorem input_white (ok : RootAux.Admissible 2 γ) {q : Family m}
    {W : WhiteNoise q.S.P q.S.ℱ} {b : Scheme 2}
    (eq : ∀ i, ClockRoot.WhiteEquation W b γ (μ i) (q.Y i) (q.v i)) :
    q.input b γ μ := by
  refine ⟨.white W,fun i => ?_⟩
  change Series.WhitePath W b γ (μ i) (q.Y i) (q.v i)
  exact ⟨⟨ok.power,ok.sub⟩,(eq i).choose,(eq i).choose_spec⟩

theorem input_jump {α : Stable.Index} (ok : RootAux.Admissible α.val γ) {q : Family m}
    {N : Stable.MarkedPRM α q.S.P q.S.ℱ} {b : Scheme α.val}
    (eq : ∀ i, ClockRoot.MarkedEquation N b γ (μ i) (q.Y i) (q.v i)) :
    q.input b γ μ := by
  refine ⟨.marked N,fun i => ?_⟩
  change Series.MarkedPath N b γ (μ i) (q.Y i) (q.v i)
  exact ⟨⟨ok.power,ok.sub⟩,(eq i).choose,(eq i).choose_spec⟩

theorem tight_vec (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (hs : ∀ n, (r n).input (s n) γ (ν n)) :
    TightRV (fun n => (r n).S.P) (fun n => (r n).vec) := by
  unfold Family.input at hs
  choose d hd using hs
  exact tight_countable (fun i => Group02.RegDensity.tight_paths (Ω:=fun n => (r n).S.Ω)
    (P:=fun n => (r n).S.P) (F:=fun n => (r n).S.ℱ) (d:=d) (c:=s)
    (Z:=fun n => (r n).Y i) (u:=fun n => (r n).v i) (init i) (fun n => hd n i))

theorem driver_law {A : ∀ n, (r n).S.Ω → D} (hm : ∀ n, Measurable (A n))
    (comm : ∀ n, (r n).S.P.map (A n) = (r 0).S.P.map (A 0)) :
    TendstoInDistribution A atTop (A 0) (fun n => (r n).S.P) (r 0).S.P := by
  refine ⟨fun n => (hm n).aemeasurable,(hm 0).aemeasurable,?_⟩
  have hconst : Tendsto (fun _ : ℕ => ((r 0).S.P.map (A 0)).toProbabilityMeasure)
      atTop (𝓝 ((r 0).S.P.map (A 0)).toProbabilityMeasure) := tendsto_const_nhds
  refine hconst.congr' (Eventually.of_forall fun n => ?_)
  exact ProbabilityMeasure.toMeasure_injective (comm n).symm

theorem tight_joint (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (hs : ∀ n, (r n).input (s n) γ (ν n))
    {A : ∀ n, (r n).S.Ω → D} (hm : ∀ n, Measurable (A n))
    (comm : ∀ n, (r n).S.P.map (A n) = (r 0).S.P.map (A 0)) :
    TightRV (fun n => (r n).S.P) (fun n ω => (A n ω,(r n).vec ω)) :=
  (tight_of_distribution (driver_law (r:=r) hm comm)).pair (tight_vec init hs)

theorem attach_vec (init : ∀ i, Tendsto (fun n => ν n i) atTop (𝓝 (μ i)))
    (hs : ∀ n, (r n).input (s n) γ (ν n))
    {A : ∀ n, (r n).S.Ω → D} (hm : ∀ n, Measurable (A n))
    (comm : ∀ n, (r n).S.P.map (A n) = (r 0).S.P.map (A 0)) :
    ∃ (φ : ℕ → ℕ) (q : ProbabilityMeasure ((r 0).S.Ω × Vec m)), StrictMono φ ∧
      MeasurePreserving (old q) (Group17.Noise.law q) (r 0).S.P ∧
      TendstoInDistribution (fun n ω => (A (φ n) ω,(r (φ n)).vec ω)) atTop
        (fun ω => (A 0 (old q ω),fields q ω)) (fun n => (r (φ n)).S.P)
        (Group17.Noise.law q) := by
  have ha := driver_law (r:=r) hm comm
  exact Group17.Noise.joint_extension (Z:=fun n => (r n).vec) (hm 0) hm
    (fun n => measurable_pi_iff.mpr fun i => path_meas
      (Group02.RegDensity.pred ((hs n).choose_spec i))
      (Group02.RegDensity.represented ((hs n).choose_spec i)))
    (tight_vec init hs) ha (tight_of_distribution ha)

theorem regime_subsequence {p : Parameters} {b : Scheme p.a} {v : ℕ → Scheme p.a}
    (h : p.Regime v b) {φ : ℕ → ℕ} (hφ : StrictMono φ) : p.Regime (v ∘ φ) b := by
  cases h with
  | fixed _ hc => exact .fixed _ hc
  | exhausting ξ hp A hi hb hf hz hex =>
    exact .exhausting (ξ ∘ φ) (fun n => hp (φ n)) (A ∘ φ) (fun n => hi (φ n))
      (fun n => hb (φ n)) (fun n => hf (φ n)) (hz.comp hφ.tendsto_atTop)
      (fun R hr => hφ.tendsto_atTop.eventually (hex R hr))

end DotIntegrals.Regularization
end
