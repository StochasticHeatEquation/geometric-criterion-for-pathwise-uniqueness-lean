import MSGRestart
import MSGErrors

/- The constants for the ancestor estimate are chosen before any first
   or second window. Only the ordinary terminal family enters that bound.
   The ordinary first-visit argument is L36's biased_from_majorant, via
   its first adapter. The restart for the second visit is proved above. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.ManySamples
open Local16 VisitPair
open Local17.Physical (powerIndex)
universe w
variable {α γ : ℝ}

open ManyLog (Ordinary Data Windows Sampling MaxSmall Below exponentA h band)

def ancestor (H D C₂ : ℝ) (p : ManyLog.Pair.{w} α γ) (i : ℕ) :=
  let u := h i / D
  let A := fun t x => {ω | ManyLog.heat (p.lowerAt (t - h i) ω) ((2*H+4)*u) x ≤
    C₂*u^powerIndex α γ}
  u^(-exponentA α γ) * Windows.bracket p (fun t x =>
    (A t x).indicator (p.piBall (t - h i) x (Real.sqrt u)))

def LocalizedAt (d : Data α γ) (L H D C₂ cA : ℝ) : Prop :=
  ∀ᶠ N : ℕ in atTop, ∀ p : ℕ → ManyLog.Pair.{w} α γ, ∀ K : ℕ → ℝ, Sampling d p K →
    Terminals L N p → Below (fun _ => cA*N)
      (fun n => ∑ i ∈ band N, ancestor H D C₂ (p n) i)

/-- The localized-ancestor-sum conclusion. No future window appears. -/
def LocalizedAncestorSum (d : Data α γ) (L : ℝ) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∃ D C₂ cA : ℝ, 2*(2*H+4) ≤ D ∧ 0 < C₂ ∧ 0 < cA ∧
    LocalizedAt.{w} d L H D C₂ cA

/-- The exact window conclusions of VisitPair.two_visits. The first
    output C is the background bound in the second ordinary estimate. -/
def TwoVisits (α γ : ℝ) : Prop :=
  ∀ᶠ H : ℝ in atTop, ∀ C₂ : ℝ, 0 < C₂ →
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ FirstWindow.{w} α γ H C₂ c C ∧
      ∃ R B U : ℝ, 8 ≤ R ∧ 0 < B ∧ 0 < U ∧ SecondWindow.{w} α γ H C R B U

variable (d : Data α γ) (W : Windows) {L cA : ℝ}

theorem ancestor_eq (p : ManyLog.Pair.{w} α γ) (i : ℕ) :
    ancestor W.H W.D W.C₂ p i = W.weight α γ i * W.ancestor p i := by
  change (W.u i)^(-exponentA α γ) * W.ancestor p i = _
  rw [Real.rpow_neg (W.u_pos i).le]
  rfl

theorem localized (e : ManyLog.Errors.{w} α γ W)
    (hA : LocalizedAt.{w} d W.lap W.H W.D W.C₂ cA) : ManyLog.Localized d W e cA := by
  filter_upwards [hA] with N hn
  intro p K hp err
  have t : Terminals W.lap N p := fun _ hε => ManyLog.Small.terminals (e:=e) err hε
  simpa only [ancestor_eq W] using hn p K hp t

/-- Identical constants and identical event functions for the lower sum
    and the downstream upper estimates on the common sampling sequence. -/
theorem fixed (e : ManyLog.Errors.{w} α γ W)
    (hA : LocalizedAt.{w} d W.lap W.H W.D W.C₂ cA) :
    ManyLog.Many d W e (W.second*W.first*cA) :=
  ManyLog.many_fixed d W e W.first_pos (localized d W e hA)
    (ToMany.first d W e) (restarted d W)

theorem common_windows (hL : 0 < L) (anc : LocalizedAncestorSum.{w} d L)
    (two : TwoVisits.{w} α γ) :
    ∃ W : Windows, W.lap = L ∧ W.c₀ = W.first/2 ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ cA : ℝ, 0 < cA ∧ LocalizedAt.{w} d L W.H W.D W.C₂ cA := by
  obtain ⟨H,hH,hloc,htwo⟩ := ((eventually_ge_atTop (32:ℝ)).and (anc.and two)).exists
  obtain ⟨D,C₂,a,hD,hC₂,ha,hA⟩ := hloc
  obtain ⟨c,C,hc,hC,one,R,B,U,hR,hB,hU,second⟩ := htwo C₂ hC₂
  let w₀ : Windows :=
    { H := H, D := D, C₂ := C₂, C₀ := C, first := c, C₁ := U, R := R, second := B,
      lap := L, H_large := hH, D_large := hD, C₂_pos := hC₂, C₀_pos := hC, first_pos := hc,
      C₁_pos := hU, R_large := hR, second_pos := hB, lap_pos := hL }
  exact ⟨w₀,rfl,rfl,half_pos hc,one,second,a,ha,hA⟩

/-- For the joint diagonal in log-gain, the full short-Laplace
    family additionally supplies its translated test profiles. -/
theorem choose_windows (hL : 0 < L) (short : ShortBalls.{w} α γ L)
    (anc : LocalizedAncestorSum.{w} d L) (two : TwoVisits.{w} α γ) :
    ∃ W : Windows, W.lap = L ∧ W.c₀ = W.first/2 ∧ 0 < W.c₀ ∧
      FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀ ∧
      SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁ ∧
      ∃ e : ManyLog.Errors.{w} α γ W, ∃ cA : ℝ, 0 < cA ∧
        LocalizedAt.{w} d L W.H W.D W.C₂ cA ∧ ManyLog.Many d W e (W.second*W.first*cA) := by
  obtain ⟨w₀,rfl,hc₀,hc,one,second,a,ha,hA⟩ := common_windows d hL anc two
  let e := ToMany.errors (W:=w₀) one second (short_profiles (W:=w₀) short)
  exact ⟨w₀,rfl,hc₀,hc,one,second,e,a,ha,hA,fixed d w₀ e hA⟩

/-- The bound can be given with a nonnegative error for every n, by
    taking the positive part of the actual deficit. -/
theorem positive_loss {f g : ℕ → ℝ} (b : Below f g) :
    ∃ r : ℕ → ℝ, (∀ n, 0 ≤ r n) ∧ Tendsto r atTop (𝓝 0) ∧ ∀ n, f n - r n ≤ g n := by
  refine ⟨fun n => max 0 (f n - g n),fun _ => le_max_left _ _,?_,?_⟩
  · apply tendsto_order.mpr
    refine ⟨fun _ h => Eventually.of_forall fun _ => h.trans_le (le_max_left _ _),?_⟩
    intro δ hδ
    filter_upwards [b.tolerance (half_pos hδ)] with n hn
    exact max_lt hδ (by linarith)
  · intro n
    exact sub_le_comm.mp (le_max_right _ _)

end Unified.ManySamples
