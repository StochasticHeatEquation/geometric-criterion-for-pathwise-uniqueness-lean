import L43L17.Meet
import L43L17.Pull25
import L43L17.StableEvolution
import L43L17.WhiteEvolution
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified
open Unified.Stable SheTheorem Group06.Disjoint
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.RealRows.Same43
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a q H K C c h : ℝ} {α : Index}
    {s v : ℝ≥0} {I : ℝ≥0 → Ω → ℝ}

open Unified.Theory07.Killing Unified.Theory10 Unified.Theory10.Window
open Unified.Theory11 Unified.Theory11.Restart43
open Unified.DotTakeover.L44
open SHEUnified.R2
open RegularizedBounds (mass)
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
variable {j : ℕ} {p : Origin Ω K q j}
    {X Y : ℝ≥0 → Ω → FiniteMeasure ℝ} {u b d : ℝ≥0 → Ω → ℝ → ℝ}
    {steps : List Stage} {E : SegmentLaw Ω} {B : GlobalLaw Ω} {R : Noise45 Ω}
    [F.IsComplete P]


open Unified.DotTakeover Unified.Theory11.BandClosure FiniteTable
open Unified.Theory11.White43
open OrderChain OrderChain.StabilityB OrderChain.Terminal OrderChain.Projection
open Unified.LinearInputs16 Unified.LinearInputs16.Unique Unified.Group16Stop
variable [F.IsRightContinuous] {L : ℝ} {U : Set ℝ}



open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open Unified.Local16.Strong
open Unified.Couple.Lip
open SHEUnified.Group19.Killed (Transport Right FixedPull)
open SHEClosed.Actual (amplitude amplitude_pred)
open SHEClosed.Actual.Tight.Series (MarkedPath WhitePath)
open Unified.Theory07.Killing (s_pos)
open DS5.Gate09
set_option maxHeartbeats 3000000
variable {γ : ℝ} {μ : FiniteMeasure ℝ} {T : ℝ≥0}
  {U₀ U₁ : Paths.Field Ω} {Z : Paths.Process Ω} {S : Set Ω} {θ : Ω → Ω}

open Unified.Theory07.Killing (s_pos)
open Group17.StableArray (futureArray)
open scoped Classical
variable {reg : Fixed 2} {W : WhiteNoise P F} {l : ℝ≥0} {A₀ : ℝ}

theorem white_order (sol : WhitePath W reg.scheme γ μ Z U₀)
    (e : Edit P F l (futureWhite W l) S θ)
    (δ : Ω → FiniteMeasure ℝ)
    (eq : ∀ᵐ z ∂P.restrict S, Z l (θ z) = Z l z + δ z) :
    ∀ᵐ z ∂P, ∀ r, (afterCut S Z l id r z).toMeasure ≤ (afterCut S Z l θ r z).toMeasure := by
  have ad : Local16.RootAux.Admissible 2 γ := ⟨by norm_num,le_rfl,sol.range.1,sol.range.2⟩
  obtain ⟨_,_,_,_,_,reader,phy⟩ := white_family.{u} reg ad
  refine ((phy sol l).orderedRestart reader e (unedited P _ e.cut) ?_).order
  filter_upwards [eq] with z hz
  rw [hz,id_eq]
  change (Z l z).toMeasure ≤ (Z l z).toMeasure + (δ z).toMeasure
  intro B
  rw [add_apply]
  exact le_self_add


def wm (reg : Fixed 2) (γ : ℝ) (S : Set Ω) (θ : Ω → Ω) (l : ℝ≥0) (U : Paths.Field Ω) :=
  Gate09.coeff reg γ (post S id l U) (post S θ l U)

omit m in
theorem order_coefficient (reg : Fixed 2) (hg : 0 ≤ γ) (t : ℝ≥0) (w : Ω) (x : ℝ)
    (he : 0 ≤ Gate09.diff U₀ U₁ t w x) :
    0 ≤ Gate09.diff (amplitude reg.scheme γ U₀) (amplitude reg.scheme γ U₁) t w x := by
  have le := sub_nonneg.mp (show 0 ≤ (U₁ t w x:ℝ) - U₀ t w x from he)
  apply sub_nonneg.mpr
  apply NNReal.coe_le_coe.mpr
  by_cases hx : x ∈ reg.A
  · simp only [amplitude,Fixed.scheme,if_pos hx]
    exact Real.toNNReal_mono (sub_le_sub
      (Real.rpow_le_rpow (add_nonneg (U₀ t w x).coe_nonneg reg.pos.le)
        (add_le_add_left le _) hg) le_rfl)
  simp [amplitude,Fixed.scheme,hx]

theorem white_root (sol : WhitePath W reg.scheme γ μ Z U₀)
    (hs : MeasurableSet[F l] S) (tr : Transport P S θ)
    (hb : ∀ᵐ z ∂P, ∀ᵐ x ∂box T univ, 0 ≤ b x.1 z x.2)
    (he : ∀ᵐ z ∂P, ∀ᵐ x ∂box T univ, b x.1 z x.2 = change S θ l U₀ x.1 z x.2) :
    Root45 P 2 T (wm reg γ S θ l U₀) b := by
  have ha : (0 : ℝ) < 2 := by norm_num
  have hg := (one_div_pos.mpr ha).le.trans sol.range.1
  have hu := sol.data.predictable
  have en := (Local16.white_regularized_bounds sol le_rfl).1.energy
  have hi := post_root tr (F.le _ _ hs) ha (amplitude_pred reg.scheme γ hu)
    (true_energy en) l T
  rw [← post_amp] at hi
  refine root_of_bound ha ?_ hi
  filter_upwards [hb,he] with z hz hw
  filter_upwards [hz,hw] with x hp h
  rw [h,wm,change,Gate09.coeff_mul reg hg sol.range.2.le]
  exact ⟨order_coefficient reg hg _ _ _ (hp.trans_eq h),sub_le_self _ (NNReal.coe_nonneg _)⟩

def white_mild (W : WhiteNoise P F) (reg : Fixed 2) (γ : ℝ)
    (Z : Paths.Process Ω) (U₀ : Paths.Field Ω) (p : Origin Ω K q j)
    (S : Set Ω) (θ : Ω → Ω) : Prop :=
  let D := Shift.white W p.t
  let B := noneInserted (after F p.t)
  let c := wm reg γ S θ p.t U₀
  let b := change S θ p.t U₀
  WhiteTable D (2-p.t) valid_line45 p.δ B c b ∧
    states D (2-p.t) valid_line45 p.δ B c b (actualGap S Z p.t θ)

end DS5.RealRows.Same43
