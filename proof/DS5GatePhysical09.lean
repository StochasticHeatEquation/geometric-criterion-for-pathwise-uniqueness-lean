import DS5GateProfile09
import CMImageProbability
import CMPhysical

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

open DotCM.Mix (physical physical_bounds penalty penalty_int penalty_cond)

def active (p : Trial P F Q H a K A h) : Set Ω := {z | 0 < p.w z}

theorem active_meas (p : Trial P F Q H a K A h) :
    MeasurableSet[F (p.t-h.toNNReal)] (active p) :=
  measurableSet_lt measurable_const p.wm

/-- Either the label is null or the normalized initial state can be filled
    outside it by a fixed point of the very same box. This is the random
    initial state required by the uniform DS5.Final moment theorems. -/
theorem fill_start [F.IsRightContinuous] [F.IsComplete P]
    {D : ClockRoot.Driver P F α} {μ : State} {v : Paths.Field Ω} {reg : Fixed α}
    (sol : SchemePath D reg.scheme γ μ X v)
    (screen : Screen p X (powerIndex α γ) L b C N) :
    (∀ᵐ z ∂P, ¬ 0 < p.w z) ∨
    ∃ g : Ω → State, Measurable[F (p.t-h.toNNReal)] g ∧
      (∀ᵐ z ∂P, g z ∈ Local18.box L) ∧ ∀ z, 0 < p.w z →
        g z = focus h (powerIndex α γ) p.x (X (p.t-h.toNNReal) z) := by
  classical
  let f := fun z => focus h (powerIndex α γ) p.x (X (p.t-h.toNNReal) z)
  have hp := physical_start screen
  by_cases hn : ∀ᵐ z ∂P, ¬ 0 < p.w z
  · exact Or.inl hn
  have hex : ∃ z, 0 < p.w z ∧ f z ∈ Local18.box L := by
    by_contra hnone
    apply hn
    filter_upwards [hp] with z hz hw
    exact hnone ⟨z,hw,hz hw⟩
  obtain ⟨z₀,_,h₀⟩ := hex
  have mf : Measurable[F (p.t-h.toNNReal)] f :=
    (Unified.Local17.Physical.focus_meas _ _ _).comp (adapted sol _)
  refine Or.inr ⟨fun z => if 0 < p.w z then f z else f z₀,
    Measurable.ite (measurableSet_lt measurable_const p.wm) mf measurable_const,?_,?_⟩
  · filter_upwards [hp] with z hz
    by_cases hw : 0 < p.w z
    · rw [if_pos hw]
      exact hz hw
    rw [if_neg hw]
    exact h₀
  intro z hz
  exact if_pos hz

/-- The white coordinate is measured on the physical cell after the
    left cut. The marked edit needs no Gaussian likelihood truncation. -/
def coordinate (p : Trial P F Q H a K A h) (D : ClockRoot.Driver P F α) : Ω → ℝ :=
  match D with
  | .white W =>
    let B := physical (p.t-h.toNNReal) h.toNNReal p.x
    fun z => W.value B z / Real.sqrt (volume.real B.carrier)
  | .marked _ => fun _ => 0

theorem coordinate_budget (p : Trial P F Q H a K A h)
    (D : ClockRoot.Driver P F α) (hh : 0 < h) :
    Integrable (fun z => coordinate p D z ^ 2) P ∧
    ∀ᵐ z ∂P, P[(fun w => coordinate p D w ^ 2) | F (p.t-h.toNNReal)] z ≤ 1 := by
  cases D with
  | white W =>
    let s := p.t-h.toNNReal
    let B := physical s h.toNNReal p.x
    obtain ⟨hp,ht,_⟩ := physical_bounds s (Real.toNNReal_pos.mpr hh) p.x
    have hi := penalty_int W B 1
    have hc := penalty_cond W B hp ht 1
    have e : penalty W B 1 = fun z => coordinate p (.white W) z ^ 2 := by
      funext z
      simp only [penalty,one_pow,div_one]
      rfl
    simp only [e,one_pow,div_one] at hi hc
    exact ⟨hi,hc.mono fun _ h => h.le⟩
  | marked D =>
    change Integrable (fun _ : Ω => (0:ℝ)^2) P ∧
      ∀ᵐ z ∂P, P[(fun _ => (0:ℝ)^2) | F (p.t-h.toNNReal)] z ≤ 1
    rw [condExp_const (F.le _)]
    exact ⟨integrable_const _, ae_of_all _ fun _ => by norm_num⟩

/-- The exit measure is the forward solution difference on *all*
    weight-positive inputs. Its values are not first restricted to p.cut. -/
def exitMass (h a : ℝ) (Δ : Ω → State) (z : Ω) := total (Δ z) / h^a
def exitFourth (h a x : ℝ) (Δ : Ω → State) (z : Ω) :=
  (fourth x (Δ z).toMeasure).toReal / (h^a * h^2)

variable {Δ : Ω → State} {c M : ℝ}

/-- These are precisely the scalar statistics needed from the normalized
    response at time one. No conditional probability is a field. -/
structure Statistics (p : Trial P F Q H a K A h) (Δ : Ω → State) (q c M : ℝ) : Prop where
  finite : ∀ᵐ z ∂P, 0 < p.w z → fourth p.x (Δ z).toMeasure ≠ ∞
  mass : Integrable (exitMass h a Δ) P
  power : Integrable (fun z => exitMass h a Δ z ^ q) P
  fourthInt : Integrable (exitFourth h a p.x Δ) P
  read : ∀ᵐ z ∂P, 0 < p.w z →
    c ≤ P[exitMass h a Δ | F (p.t-h.toNNReal)] z ∧
    P[(fun w => exitMass h a Δ w ^ q) | F (p.t-h.toNNReal)] z ≤ M ∧
    P[exitFourth h a p.x Δ | F (p.t-h.toNNReal)] z ≤ M

def charge (p : Trial P F Q H a K A h) (D : ClockRoot.Driver P F α)
    (Δ : Ω → State) : Ω → ℝ :=
  exitFourth h a p.x Δ + (fun z => coordinate p D z ^ 2)

theorem to_budget (p : Trial P F Q H a K A h) (D : ClockRoot.Driver P F α)
    (hh : 0 < h) (hq : 1 < q) (stat : Statistics p Δ q c M) :
    Budget P (F (p.t-h.toNNReal)) (active p) q c M (M+1)
      ((active p).indicator (exitMass h a Δ)) (charge p D Δ) := by
  let s := p.t-h.toNNReal
  have ms := active_meas p
  have mm := F.le _ _ ms
  have e : (fun z => (active p).indicator (exitMass h a Δ) z ^ q) =
      (active p).indicator (fun z => exitMass h a Δ z ^ q) := by
    funext z
    by_cases hz : z ∈ active p
    · simp only [indicator_of_mem hz]
    simp only [indicator_of_notMem hz, Real.zero_rpow (zero_lt_one.trans hq).ne']
  obtain ⟨iz,ez⟩ := coordinate_budget p D hh
  have pos : 0 < h^a := Real.rpow_pos_of_pos hh a
  refine ⟨?_,ae_of_all _ fun _ hz => indicator_of_notMem hz _,stat.mass.indicator mm,
    by rw [e]; exact stat.power.indicator mm,stat.fourthInt.add iz,?_,?_,?_⟩
  · refine ae_of_all _ fun z => ⟨?_,?_⟩
    · exact indicator_nonneg (fun _ _ => div_nonneg measureReal_nonneg pos.le) _
    · exact add_nonneg (div_nonneg ENNReal.toReal_nonneg (mul_nonneg pos.le (sq_nonneg h)))
        (sq_nonneg _)
  · filter_upwards [stat.read,condExp_indicator stat.mass ms] with z hz h₁ hs
    rw [h₁,indicator_of_mem hs]
    exact (hz hs).1
  · rw [e]
    filter_upwards [stat.read,condExp_indicator stat.power ms] with z hz h₁ hs
    rw [h₁,indicator_of_mem hs]
    exact (hz hs).2.1
  · unfold charge
    filter_upwards [stat.read,ez,condExp_add stat.fourthInt iz (F s)] with z hz h₁ h₂ hs
    rw [h₂,Pi.add_apply]
    exact add_le_add (hz hs).2.2 h₁

/-- The physical smallness requirement is precisely the Room predicate
    of the original trial. Its radius 1 suffices for this box. -/
theorem room_at_scale {k ξ₀ : ℝ} {reg : Fixed α}
    (p : Trial P F Q H a K A h) (hh : 0 < h) (hu : h ≤ 1)
    (room : Room reg (ξ₀ * h^k) 1) :
    reg.ξ / h^k ≤ ξ₀ ∧
      (α < 2 → DS5.Moments.spaceBox ⊆ (fun y => p.x + Real.sqrt h*y) ⁻¹' reg.A) := by
  refine ⟨(div_le_iff₀ (Real.rpow_pos_of_pos hh k)).mpr room.1,?_⟩
  intro lt y hy
  apply room.2 lt
  have h₁ : Real.sqrt h ≤ 1 := by
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hu
  have h₂ : |y| ≤ 1 := abs_le.mpr ⟨by linarith [hy.1],by linarith [hy.2]⟩
  have h₃ : |Real.sqrt h*y| ≤ 1 := by
    rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg h)]
    exact (mul_le_of_le_one_right (Real.sqrt_nonneg h) h₂).trans h₁
  exact abs_le.mp ((abs_add_le _ _).trans (add_le_add p.tx.2.2 h₃))

#print axioms active_meas
#print axioms room_at_scale
#print axioms fill_start
#print axioms coordinate_budget
#print axioms to_budget
end DS5.Gate09
