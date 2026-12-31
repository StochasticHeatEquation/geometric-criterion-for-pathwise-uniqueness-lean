import DotStopGraph

open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open Unified Unified.Local16 Unified.Laplace30 Unified.Laplace30.Coarse
open scoped NNReal ENNReal Topology
noncomputable section
namespace DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
universe u
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
local instance : BorelSpace Unified.Laplace30.State := Unified.Theory15.stateBorel

variable {α γ K e R δ : ℝ} {T : ℝ≥0} {r : Regularization α}
    {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {D : ClockRoot.Driver P F α} {X : Paths.Process Ω} {a : Paths.Field Ω}
    {μ : Unified.Laplace30.State}

/-- An interval can be represented by a finite-rank projection, a compensated
jump increment, or any sequence of such centered approximants. The law is
always the original P. The almost sure hypothesis may use a subsequence. -/
def ClosedIncrement (F : Filtration ℝ≥0 m) (P : Measure Ω) (s t : ℝ≥0) (Y : Ω → ℝ) : Prop :=
  ∃ Z : ℕ → Ω → ℝ, (∀ j, Increment F P s t (Z j)) ∧
    (∀ᵐ ω ∂P, Tendsto (fun j => Z j ω) atTop (𝓝 (Y ω))) ∧
    (∀ j, Integrable (fun ω => Y ω - Z j ω) P) ∧
    Tendsto (fun j => ∫ ω, |Y ω - Z j ω| ∂P) atTop (𝓝 0)

theorem centered_martingale (sol : SchemePath D r.scheme γ μ X a) (n : ℕ)
    (h : ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ClosedIncrement F P s t
      (fun ω => centered r γ K e R δ T μ X a n t ω - centered r γ K e R δ T μ X a n s ω)) :
    Martingale (centered r γ K e R δ T μ X a n) F P := by
  apply clipped_martingale (T:=T)
  · filter_upwards [(scheme_data sol).initial] with ω hw
    simp [centered,centeredStop,Unified.Laplace30.Coarse.stoppedValue,hw]
  · intro t
    funext ω
    simp only [centered,centeredStop,min_assoc,min_self]
  · intro s t hs ht
    obtain ⟨Z,hZ,hw,hi,hl⟩ := h s t hs ht
    exact limit_increment hZ hw hi hl

theorem raw_graph (ok : RootAux.Admissible α γ) (sol : SchemePath D r.scheme γ μ X a)
    (hk : 0 < K) (he : 0 < e) (hd : 0 < δ)
    (graph : ∀ n : ℕ, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0)) →
      ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ClosedIncrement F P s t
        (fun ω => centered r γ K e R δ T μ X a n t ω - centered r γ K e R δ T μ X a n s ω)) :
    RawStops r γ K e R δ T P μ X a := by
  apply LocalMartingaleIdentity.raw _ sol
  exact from_centered ok sol hk he hd
    (fun n => centered_martingale sol n (graph n (cut_stop (scheme_data sol).predictable T n)))

def GraphInput (r : Regularization α) (γ : ℝ) (T : ℝ≥0) : Prop :=
  ∀ (Ω : Type u) [m : MeasurableSpace Ω] (Q : Measure Ω) [IsProbabilityMeasure Q]
    (F : Filtration ℝ≥0 m) [F.IsComplete Q] [F.IsRightContinuous]
    (D : ClockRoot.Driver Q F α) (μ : Unified.Laplace30.State)
    (X : Paths.Process Ω) (a : Paths.Field Ω),
    SchemePath D r.scheme γ μ X a → ∀ K e R δ : ℝ,
    0 < K → 0 < e → 0 < R → 0 < δ → δ ≤ 1 →
    ∀ n : ℕ, IsStoppingTime F (fun ω => (cut a T n ω : WithTop ℝ≥0)) →
    ∀ s t : ℝ≥0, s ≤ t → t ≤ T → ClosedIncrement F Q s t
      (fun ω => centered r γ K e R δ T μ X a n t ω - centered r γ K e R δ T μ X a n s ω)

theorem graph_raw (ok : RootAux.Admissible α γ) (g : GraphInput.{u} r γ T) :
    RawIto.{u} r γ T := by
  intro Ω m Q ip F iF jF D μ X a hs K e R δ hK he hR hd h1
  exact raw_graph ok hs hK he hd (g Ω Q F D μ X a hs K e R δ hK he hR hd h1)

end DotIntegrals.Localized.Link30.FixedGrid.PhysicalStop
end
