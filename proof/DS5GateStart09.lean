import DS5GatePhysical09

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open Unified.Local16
open Unified.Local16.Strong (Fixed State)
open Unified.Local17.Physical (powerIndex focus)
open Unified.DotTakeover.Zoom (flag supProfile initial initial_meas adapted
  final_interval_profile profile_threshold short_actual box_iff exceeds profile)
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open scoped NNReal ENNReal ProbabilityTheory
namespace DS5.Gate09
set_option maxHeartbeats 2000000
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {Q H a K A h α γ q b C L d R e T : ℝ}
    {p : Trial P F Q H a K A h} {X : Paths.Process Ω} {N : ℕ}
variable {k c M : ℝ} {D : ClockRoot.Driver P F α}
    {θ : Ω → Ω} {Δ : Ω → State}

def cap09 (d R e T : ℝ) := max R (max (R/e/d) T)

/-- The only Gaussian restriction is on the unshifted coordinate.
    With a one-mark edit the coordinate is zero. -/
def selected (p : Trial P F Q H a K A h) (X : Paths.Process Ω)
    (θ : Ω → Ω) (Δ : Ω → State) (D : ClockRoot.Driver P F α) (k d B : ℝ) : Set Ω :=
  {z | 0 < p.w z ∧ X p.t (θ z) = X p.t z + Δ z ∧
       d*h^a ≤ total (Δ z) ∧ total (Δ z) ≤ A*h^a ∧
       Profile p.x k A h (Δ z) (X p.t z) ∧ |coordinate p D z| ≤ B}

theorem changed (hd : 0 < d) (hh : 0 < h) {B : ℝ} {z : Ω}
    (hsel : z ∈ selected p X θ Δ D k d B) : θ z ≠ z := by
  intro he
  have ht := congrArg total hsel.2.1
  rw [he,total_add] at ht
  have hp := mul_pos hd (Real.rpow_pos_of_pos hh a)
  linarith only [ht,hp,hsel.2.2.1]

theorem retained (hh : 0 < h) (hu : h ≤ 1) (lim : Limits q c M (M+1) d R e)
    (cap : cap09 d R e T ≤ A)
    (stat : Statistics p Δ q c M)
    (order : ∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) :
    ∀ᵐ z ∂P, z ∈ active p →
      d ≤ (active p).indicator (exitMass h a Δ) z →
      (active p).indicator (exitMass h a Δ) z ≤ R →
      charge p D Δ z ≤ R/e → z ∉ bad p X k T →
      z ∈ selected p X θ Δ D k d (Real.sqrt (R/e)) ∧ θ z ≠ z := by
  have ha := Real.rpow_pos_of_pos hh a
  unfold cap09 at cap
  have hr : R ≤ A := (le_max_left _ _).trans cap
  have hmax : max (R/e/d) T ≤ A := (le_max_right _ _).trans cap
  have he : R/e/d ≤ A := (le_max_left _ _).trans hmax
  have ht : T ≤ A := (le_max_right _ _).trans hmax
  have pa := lim.high.trans_le hr
  filter_upwards [order,stat.finite] with z hz hfin hs hlo hhi hcost hbad
  rw [indicator_of_mem hs,exitMass] at hlo hhi
  have lo := (le_div_iff₀ ha).mp hlo
  have hi := (div_le_iff₀ ha).mp hhi
  have cp : 0 < h^a * h^2 := by positivity
  change exitFourth h a p.x Δ z + coordinate p D z ^ 2 ≤ R/e at hcost
  have hy := (le_add_of_nonneg_right (sq_nonneg (coordinate p D z))).trans hcost
  have hz₂ : coordinate p D z ^ 2 ≤ R/e :=
    (le_add_of_nonneg_left (show 0 ≤ exitFourth h a p.x Δ z from
      div_nonneg ENNReal.toReal_nonneg cp.le)).trans hcost
  have hZ : |coordinate p D z| ≤ Real.sqrt (R/e) := by
    simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hz₂
  have hj : (fourth p.x (Δ z).toMeasure).toReal ≤ total (Δ z) * (A*h^2) := by
    refine ((div_le_iff₀ cp).mp hy).trans ?_
    calc
      R/e * (h^a * h^2) ≤ (A*d) * (h^a * h^2) :=
        mul_le_mul_of_nonneg_right ((div_le_iff₀ lim.low).mp he) cp.le
      _ = d*h^a * (A*h^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right lo (by positivity)
  have h4 : fourth p.x (Δ z).toMeasure ≤ (Δ z).toMeasure univ * ENNReal.ofReal (A*h^2) := by
    have hn : 0 ≤ total (Δ z) := measureReal_nonneg
    have hl := ENNReal.ofReal_le_ofReal hj
    rw [ENNReal.ofReal_toReal (hfin hs), ENNReal.ofReal_mul hn, total, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hl
    exact hl
  have hp : Profile p.x k A h (Δ z) (X p.t z) := by
    refine ⟨h4,?_⟩
    intro l hl hu'
    have pos := hh.trans_le hl
    have hle : profile (X p.t z) k p.x l ≤ T := le_of_not_gt fun hc =>
      hbad ((exceeds (k:=k) (x:=p.x) (A:=T) hh hu (X p.t z)).mpr ⟨l,⟨hl,hu'⟩,hc⟩)
    unfold profile at hle
    rw [Real.rpow_neg pos.le,← div_eq_inv_mul] at hle
    exact (div_le_iff₀ (Real.rpow_pos_of_pos pos k)).mp (hle.trans ht)
  have sel : z ∈ selected p X θ Δ D k d (Real.sqrt (R/e)) :=
    ⟨hs,hz hs,lo,hi.trans (mul_le_mul_of_nonneg_right hr ha.le),hp,hZ⟩
  exact ⟨sel,changed lim.low hh sel⟩

theorem start [F.IsRightContinuous] [F.IsComplete P]
    {μ : State} {v : Paths.Field Ω} {reg : Fixed α}
    (hq : 1 < q) (hb : 0 < b) (hb' : b < 1) (hn : 1 ≤ N) (hh : h = b^N)
    (lim : Limits q c M (M+1) d R e) (cap : cap09 d R e T ≤ A)
    (last : Last.{u} α γ b C T (d/R))
    (sol : SchemePath D reg.scheme γ μ X v)
    (screen : Screen p X (powerIndex α γ) L b C N)
    (stat : Statistics p Δ q c M)
    (order : ∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z)
    (includeGate : ∀ᵐ z ∂P,
      z ∈ selected p X θ Δ D (powerIndex α γ) d (Real.sqrt (R/e)) → θ z ≠ z → z ∈ p.cut) :
    ∀ᵐ w ∂P, 0 < p.w w → (d/R)/2 ≤ P[p.gate | F (p.t-h.toNNReal)] w := by
  have hp : 0 < h := hh.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := hh.trans_le (pow_le_one₀ hb.le hb'.le)
  obtain ⟨mb,miss⟩ := at_trial last hb hb' hn hh sol screen
  refine lower (F.le _) hq lim (to_budget p D hp hq stat)
    (F.le p.t _ p.mc) mb ?_ miss
  have ret := retained (D:=D) (k:=powerIndex α γ) hp hu lim cap stat order
  filter_upwards [ret,includeGate] with z hr inc hs lo hi hv hb₀
  obtain ⟨good,ne⟩ := hr hs lo hi hv hb₀
  exact inc good ne

#print axioms changed
#print axioms retained
#print axioms start
end DS5.Gate09
