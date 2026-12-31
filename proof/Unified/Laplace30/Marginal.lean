import Unified.Laplace30.DeltaHeat

/-! For a SchemeTerminal family, the law at any start can be replaced
by the law of any other given ordinary realization. -/
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified.Local16 Unified.Local18
open Unified.Local17.Physical (powerIndex)
open G23.JointLaw (whiteRecord)
open Group17.StableArray (fullArray futureArray)
open SHEUnified.Group22.PathReader (leftDensity)
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Laplace30

universe u
local instance : BorelSpace State := Theory15.stateBorel
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

variable {α γ : ℝ} {Ω : Type u} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
    [F.IsComplete P] [F.IsRightContinuous]
    {r : Regularization α} {X Y : Paths.Process Ω} {s h : ℝ≥0}
    {D : ClockRoot.Driver P F α} {μ ν : State} {a b : Paths.Field Ω}

theorem reader_marginal {E : Type} [MeasurableSpace E] {ρ : Measure E}
    {N : Ω → E} {f : Strong.Reader E} (mf : Measurable f)
    (law : MeasurePreserving N P ρ)
    (he : ∀ᵐ ω ∂P, ∀ t, (f (μ,N ω)).val t = X t ω) (T : ℝ≥0) :
    P.map (X T) = ρ.map (fun e => (f (μ,e)).val T) := by
  have mg : Measurable (fun e => (f (μ,e)).val T) :=
    (measurable_pi_apply T).comp (measurable_subtype_coe.comp
      (mf.comp measurable_prodMk_left))
  rw [←law.map_eq,Measure.map_map mg law.measurable]
  exact Measure.map_congr (he.mono fun _ hw => (hw T).symm)

theorem SchemeTerminal.map_B106 {T : ℝ≥0} {K : Terminal}
    (hs : SchemeTerminal.{u} r γ T K)
    (ok : RootAux.Admissible α γ) (hx : SchemePath D r.scheme γ μ X a) :
    K μ = P.map (X T) := by
  obtain ⟨Λ,n,R,iq,G,iG,jG,D',Y,w,hy,eq⟩ := hs μ
  let _ := n
  let _ := iq
  let _ := iG
  let _ := jG
  rw [eq]
  cases D with
  | white W =>
    obtain ⟨W',e⟩ := white_index D' rfl
    change D' = .white W' at e
    rw [e] at hy
    obtain ⟨ρ,iρ,K',iK,f,hf,_,H⟩ := Strong.white_regular_input.{u} r.regular ok
    exact (reader_marginal (μ := μ) (X := Y) hf.measurable (H W').1
      (((H W').2 μ).2.2.2.1 hy).1 T).trans
      (reader_marginal (μ := μ) (X := X) hf.measurable (H W).1
        (((H W).2 μ).2.2.2.1 hx).1 T).symm
  | @marked δ N =>
    obtain ⟨N',e⟩ := jump_index D' δ rfl
    change D' = .marked N' at e
    rw [e] at hy
    obtain ⟨ρ,iρ,K',iK,f,hf,_,H⟩ := Strong.marked_regular_input.{u} δ r.regular ok
    exact (reader_marginal (μ := μ) (X := Y) hf.measurable (H N').1
      (((H N').2 μ).2.2.2.1 hy).1 T).trans
      (reader_marginal (μ := μ) (X := X) hf.measurable (H N).1
        (((H N).2 μ).2.2.2.1 hx).1 T).symm

theorem SchemeTerminal.delta_heat {T : ℝ≥0} {K : Terminal}
    (hs : SchemeTerminal.{u} r γ T K) (ok : RootAux.Admissible α γ) (ht : 0 < T)
    {f : ℝ → ℝ} {L : ℝ} (hf : Test f L) (μ ν : State) :
    0 ≤ delta K f μ ν ∧ delta K f μ ν ≤ ∫ x, smooth T f x ∂ν.toMeasure := by
  obtain ⟨Λ,n,R,iq,G,iG,jG,D',Y,w,hy,eq⟩ := hs μ
  let _ := n
  let _ := iq
  let _ := iG
  let _ := jG
  obtain ⟨U,z,hx,_⟩ := all_starts_B106 D' r ok (μ+ν)
  have mp : Measurable (payoff f) := hf.obs_meas.neg.exp
  have mx := ((scheme_data hx).adapted T).mono (G.le T) le_rfl
  have my := ((scheme_data hy).adapted T).mono (G.le T) le_rfl
  unfold delta value
  rw [eq,hs.map_B106 ok hx,integral_map mx.aemeasurable mp.aestronglyMeasurable,
    integral_map my.aemeasurable mp.aestronglyMeasurable]
  exact delta_heat_B106 ok hx hy ht hf

end Unified.Laplace30
