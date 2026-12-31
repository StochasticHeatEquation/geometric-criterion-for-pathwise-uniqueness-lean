import DotL11ToVisits
import Unified.VisitPair.RescaleWindow
import Unified.VisitPair.RescaleRecord

/- L11 R6 supplies the actual LocalInput family. The remaining two
Laplace inputs retain L30's assigned interfaces. The constants precede
all physical spaces, regularizations, grids and centers. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair.Link
open Local16
open Local17.Physical (powerIndex)
open DotIntegrals.Localized (horizon)
open DotIntegrals.Localized.Link30 (Half LowerRoute Comparison AllCorrelation)

universe w j
variable {α γ H C₂ c C L : ℝ}

/-- A fixed positive grid and the normalized G23 request on its original
mass. The law and both same-noise paths may change with n. -/
def SamplingUse (win : FirstWindow.{w} α γ H C₂ c C) : Prop :=
  ∀ {Ω : ℕ → Type w} [ms : ∀ n, MeasurableSpace (Ω n)]
    {P : ∀ n, Measure (Ω n)} [_ip : ∀ n, IsProbabilityMeasure (P n)]
    {F : ∀ n, Filtration ℝ≥0 (ms n)} [_iF : ∀ n, (F n).IsComplete (P n)]
    [_rF : ∀ n, (F n).IsRightContinuous]
    {d : ∀ n, ClockRoot.Driver (P n) (F n) α} {b : ℕ → Strong.Fixed α}
    {X Y : ∀ n, Paths.Process (Ω n)} {v v' : ∀ n, Paths.Field (Ω n)}
    {μ ν : ℕ → State} {err : ℕ → ℝ} {h u : ℝ},
    (∀ n, SchemePath (d n) (b n).scheme γ (μ n+ν n) (X n) (v n)) →
    (∀ n, SchemePath (d n) (b n).scheme γ (μ n) (Y n) (v' n)) →
    (∀ n, 0 < total (ν n)) → ∀ hu : 0 < u, u ≤ h → h ≤ 1 →
    Majorant (FirstWindow.requestOne.{w,j} win (powerIndex α γ) u 2 1 hu (by norm_num) zero_lt_one)
      (fun n => (b n).ξ) (fun n => (b n).A) (fun n => total (ν n)) err →
    (∀ δ : ℝ, 0 < δ → Tendsto (fun n =>
      (Q (P n) (X n) (Y n) (total (ν n))).real (exceed (X n) (Y n) δ)) atTop (𝓝 0)) →
    0 < c/2 ∧ 0 < c ∧ 0 < C ∧
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧
      ∀ᶠ n in atTop,
        c * bracket (fromGrid (P n) (X n) (Y n) (total (ν n)) h u (powerIndex α γ) H C₂) - r n ≤
          bracket (toGrid (P n) (X n) (Y n) (total (ν n)) h u (powerIndex α γ) H C c)

theorem sampling_use (hH : 32 ≤ H) (hc : 0 < c) (hC : 0 < C)
    (win : FirstWindow.{w} α γ H C₂ c C) : SamplingUse.{w,j} win := by
  unfold SamplingUse
  intro Ω ms P ip F iF rF d b X Y v v' μ ν err h u hx hy hz hu uh hh maj tail
  exact biased_from_majorant (d:=d) (b:=b) (win:=win)
    hx hy hz hu uh hh (show powerIndex α γ = powerIndex α γ from rfl) hH hc hC maj tail

/-- Both ordinary estimates, together with their downstream use at each
fixed grid. The L11 comparison input admits both of its original branches. -/
theorem two_visits_linked (ok : RootAux.Admissible α γ)
    (hH : horizon 1 γ ≤ H)
    (br : ∃ a B, 0 < a ∧ 0 < B ∧ Half.{w} α γ a B)
    (ito : LowerRoute.{w} α γ)
    (pass : Comparison.{w} ⟨ok.lower,ok.upper⟩ ⟨ok.power,ok.sub⟩)
    (cor : AllCorrelation.{w} α γ)
    (hL : 0 ≤ L) (sh : ShortInput.{w} α γ (powerIndex α γ + 1/2) L)
    (modi : ∀ C₂ : ℝ, 0 < C₂ → ∃ A E, 0 < A ∧ 0 < E ∧ ModifiedInput.{w} α γ H C₂ A E) :
    ∀ C₂ : ℝ, 0 < C₂ → ∃ c C, 0 < c ∧ 0 < C ∧
      ∃ win : FirstWindow.{w} α γ H C₂ c C, SamplingUse.{w,j} win ∧
        ∃ R B U, 8 ≤ R ∧ 0 < B ∧ 0 < U ∧ SecondWindow.{w} α γ H C R B U := by
  have h₀ : 32 ≤ H := (le_max_left 32 _).trans hH
  have hp : 0 < α := zero_lt_one.trans ok.lower
  have hd : 0 < α-α*γ := sub_pos.mpr (mul_lt_of_lt_one_right hp ok.sub)
  have hk : 0 ≤ powerIndex α γ := by
    unfold powerIndex
    exact div_nonneg (by linarith [ok.upper]) (by positivity)
  have loc := L11.local_input ok hH br ito pass cor
  intro C₂ hC₂
  obtain ⟨c,C,hc,hC,win,hnext⟩ := two_visits h₀
    (show 0 ≤ powerIndex α γ + 1/2 by positivity) hL sh modi loc C₂ hC₂
  exact ⟨c,C,hc,hC,win,sampling_use h₀ hc hC win,hnext⟩

end Unified.VisitPair.Link
