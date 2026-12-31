import Unified.Laplace30.SchemeShort
import DotMass

/-! Extract the actual one-dimensional panel at an arbitrary positive
time from the production L11 all-slices conclusion. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local17.Physical DotIntegrals.Regularization
open SHEClosed.Actual.Tight.Series (WhitePath MarkedPath)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
attribute [local instance] G23.JointLaw.Space.m G23.JointLaw.Space.prob
  G23.JointLaw.Space.complete G23.JointLaw.Space.rc
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] DotIntegrals.Regularization.ambient_polish
local instance ambMeas (m : ℕ) : MeasurableSpace (Ambient m) := borel _
local instance ambBorel (m : ℕ) : BorelSpace (Ambient m) := ⟨rfl⟩
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 170000

theorem all_slices_state {q : ℕ → Family.{u} 1} {S : G23.JointLaw.Space.{u}}
    {X : ∀ n, (q n).S.Ω → G23.Fields.Observed G23.Fields.slabs 1}
    {L : S.Ω → G23.Fields.Observed G23.Fields.slabs 1}
    {Z : Fin 1 → Paths.Process S.Ω}
    (h : AllSlices (fun n => (q n).S.P) S.P X L (fun n => (q n).Y) Z)
    {T : ℝ≥0} (ht : 0 < T) :
    TendstoInDistribution (fun n => (q n).Y 0 T) atTop (Z 0 T)
      (fun n => (q n).S.P) S.P := by
  have hh := h 1 (fun _ => 0) (fun _ => T) (fun _ => ht)
  have cf : Continuous (fun p : Block 1 1 => p.2 0) :=
    (continuous_apply _).comp continuous_snd
  exact hh.continuous_comp cf

theorem Vanishing.regime {α γ : ℝ} (ok : RootAux.Admissible α γ)
    {r : ℕ → Regularization α} (hv : Vanishing r)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) :
    (config ok).Regime (fun n => (r (φ n)).scheme) .power :=
  .exhausting (fun n => (r (φ n)).ξ) (fun n => (r (φ n)).positive)
    (fun n => (r (φ n)).D) (fun n => (r (φ n)).interval)
    (fun n => (r (φ n)).bounded) (fun n => (r (φ n)).full)
    (hv.1.comp hφ.tendsto_atTop)
    (fun R _ => hφ.tendsto_atTop.eventually (hv.2 _ isCompact_Icc.isBounded))

theorem white_index {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 m} {α : ℝ}
    (L : ClockRoot.Driver Q G α) (h : α = 2) :
    ∃ W : WhiteNoise Q G, (h ▸ L : ClockRoot.Driver Q G 2) = .white W := by
  cases L with
  | white W => exact ⟨W,rfl⟩
  | @marked δ N => exact ((ne_of_lt δ.property.2) h).elim

theorem jump_index {Ω : Type u} [m : MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {G : Filtration ℝ≥0 m} {α : ℝ}
    (L : ClockRoot.Driver Q G α) (δ : Stable.Index) (h : α = δ.val) :
    ∃ N : Stable.MarkedPRM δ Q G, (h ▸ L : ClockRoot.Driver Q G δ.val) = .marked N := by
  cases L with
  | white W => exact ((ne_of_lt δ.property.2) h.symm).elim
  | @marked ε N =>
    have he : ε = δ := Subtype.ext h
    subst ε
    exact ⟨N,rfl⟩

theorem pack_terminal {α γ : ℝ} {T : ℝ≥0} {r : Regularization α} {P : Terminal}
    (h : SchemeTerminal.{u} r γ T P) (μ : State) :
    ∃ (q : Family.{u} 1) (D : ClockRoot.Driver q.S.P q.S.ℱ α),
      SchemePath D r.scheme γ μ (q.Y 0) (q.v 0) ∧ P μ = q.S.P.map (q.Y 0 T) := by
  obtain ⟨Ω,m,Q,ip,G,iG,jG,D,X,a,hs,he⟩ := h μ
  letI := m
  letI := ip
  letI := iG
  letI := jG
  exact ⟨⟨G23.JointLaw.Space.mk Ω Q G,fun _ => X,fun _ => a⟩,D,hs,he⟩

theorem white_terminal {γ : ℝ} {T : ℝ≥0} {r : Regularization 2} {P : Terminal}
    (h : SchemeTerminal.{u} r γ T P) (μ : State) :
    ∃ (q : Family.{u} 1) (W : WhiteNoise q.S.P q.S.ℱ),
      ClockRoot.WhiteEquation W r.scheme γ μ (q.Y 0) (q.v 0) ∧
      P μ = q.S.P.map (q.Y 0 T) := by
  obtain ⟨q,D,hs,hq⟩ := pack_terminal h μ
  obtain ⟨W,e⟩ := white_index D rfl
  change D = .white W at e
  rw [e] at hs
  change WhitePath W _ _ _ _ _ at hs
  exact ⟨q,W,⟨hs.data,hs.equation⟩,hq⟩

theorem marked_terminal (δ : Stable.Index) {γ : ℝ} {T : ℝ≥0}
    {r : Regularization δ.val} {P : Terminal}
    (h : SchemeTerminal.{u} r γ T P) (μ : State) :
    ∃ (q : Family.{u} 1) (N : Stable.MarkedPRM δ q.S.P q.S.ℱ),
      ClockRoot.MarkedEquation N r.scheme γ μ (q.Y 0) (q.v 0) ∧
      P μ = q.S.P.map (q.Y 0 T) := by
  obtain ⟨q,D,hs,hq⟩ := pack_terminal h μ
  obtain ⟨N,e⟩ := jump_index D δ rfl
  change D = .marked N at e
  rw [e] at hs
  change MarkedPath N _ _ _ _ _ at hs
  exact ⟨q,N,⟨hs.data,hs.equation⟩,hq⟩

end Unified.Laplace30
