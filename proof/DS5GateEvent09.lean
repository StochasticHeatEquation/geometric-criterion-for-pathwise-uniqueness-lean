import DS5GateStart09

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

/-- Representatives at the physical end time. These will be read off
    the adapted normalized solution at 1, with its actual law. -/
def Snapshot (p : Trial P F Q H a K A h) (Δ : Ω → State) : Prop :=
  ∃ U V : Ω → ℝ, Measurable[F p.t] U ∧ Measurable[F p.t] V ∧
    exitMass h a Δ =ᵐ[P] U ∧ exitFourth h a p.x Δ =ᵐ[P] V

/-- There is a concrete past-measurable event. The arbitrary Trial.cut
    has no influence on its construction or on its probability. -/
def Ticket (p : Trial P F Q H a K A h) (X : Paths.Process Ω) (θ : Ω → Ω)
    (Δ : Ω → State) (D : ClockRoot.Driver P F α) (k d B p₀ : ℝ) : Prop :=
  ∃ E : Set Ω, MeasurableSet[F p.t] E ∧
    (∀ᵐ z ∂P, z ∈ E → z ∈ selected p X θ Δ D k d B ∧ θ z ≠ z) ∧
    ∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[flag E | F (p.t-h.toNNReal)] z

theorem coordinate_meas (p : Trial P F Q H a K A h) (D : ClockRoot.Driver P F α)
    (hh : 0 < h) (hu : h ≤ 1) : Measurable[F p.t] (coordinate p D) := by
  cases D with
  | white W =>
    let s := p.t-h.toNNReal
    let B := DotCM.Mix.physical s h.toNNReal p.x
    have ht : h.toNNReal ≤ p.t :=
      Real.toNNReal_le_iff_le_coe.mpr (by linarith [p.tx.1])
    have past := (DotCM.Mix.physical_bounds s (Real.toNNReal_pos.mpr hh) p.x).2.2
    have eq : s+h.toNNReal = p.t := tsub_add_cancel_of_le ht
    rw [eq] at past
    exact (W.past p.t B past).div_const _
  | marked D => exact measurable_const

theorem make_ticket [F.IsRightContinuous] [F.IsComplete P]
    {μ : State} {v : Paths.Field Ω} {reg : Fixed α}
    (hq : 1 < q) (hb : 0 < b) (hb' : b < 1) (hn : 1 ≤ N) (hh : h = b^N)
    (lim : Limits q c M (M+1) d R e) (cap : cap09 d R e T ≤ A)
    (last : Last.{u} α γ b C T (d/R))
    (sol : SchemePath D reg.scheme γ μ X v)
    (screen : Screen p X (powerIndex α γ) L b C N)
    (stat : Statistics p Δ q c M)
    (order : ∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z)
    (snap : Snapshot p Δ) :
    Ticket p X θ Δ D (powerIndex α γ) d (Real.sqrt (R/e)) ((d/R)/2) := by
  have hp : 0 < h := hh.symm ▸ pow_pos hb N
  have hu : h ≤ 1 := hh.trans_le (pow_le_one₀ hb.le hb'.le)
  obtain ⟨U,V,mu,mv,eu,ev⟩ := snap
  let k := powerIndex α γ
  let J := fun z => V z + coordinate p D z ^ 2
  let E := active p ∩ {z | d ≤ U z} ∩ {z | U z ≤ R} ∩
    {z | J z ≤ R/e} ∩ (bad p X k T)ᶜ
  have ma : MeasurableSet[F p.t] (active p) :=
    F.mono (show p.t-h.toNNReal ≤ p.t from tsub_le_self ..) _ (active_meas p)
  have mj : Measurable[F p.t] J := mv.add ((coordinate_meas p D hp hu).pow_const (2:ℕ))
  have mi : MeasurableSet[F p.t] (bad p X k T) :=
    Unified.DotTakeover.Zoom.tail_meas (adapted sol) hp hu k p.x T p.t
  have me : MeasurableSet[F p.t] E :=
    (((ma.inter (measurableSet_le measurable_const mu)).inter
      (measurableSet_le mu measurable_const)).inter
      (measurableSet_le mj measurable_const)).inter mi.compl
  have ec : charge p D Δ =ᵐ[P] J := ev.mono fun z hv =>
    congrArg (fun r : ℝ => r + coordinate p D z ^ 2) hv
  have ret := retained (D:=D) (k:=k) hp hu lim cap stat order
  refine ⟨E,me,?_,?_⟩
  · filter_upwards [ret,eu,ec] with z hr he he' hz
    rcases hz with ⟨⟨⟨⟨ha,lo⟩,hi⟩,hc⟩,hn⟩
    refine hr ha ?_ ?_ ?_ hn
    · rw [indicator_of_mem ha,he]
      exact lo
    · rw [indicator_of_mem ha,he]
      exact hi
    rw [he']
    exact hc
  obtain ⟨mb,miss⟩ := at_trial last hb hb' hn hh sol screen
  refine lower (F.le _) hq lim (to_budget p D hp hq stat)
    (F.le _ _ me) mb ?_ miss
  filter_upwards [eu,ec] with z he he' hs lo hi hc notBad
  rw [indicator_of_mem hs,he] at lo hi
  rw [he'] at hc
  exact ⟨⟨⟨⟨hs,lo⟩,hi⟩,hc⟩,notBad⟩

/-- Transfer the ticket to the final Trial after trimming by a null set.
    The interim trial can be replaced, so there is no circular requirement
    to know the retained set when constructing the weights. -/
theorem gate_trim {p₀ : ℝ} {E : Set Ω} (me : MeasurableSet[F p.t] E)
    (hit : ∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[flag E | F (p.t-h.toNNReal)] z)
    {Q' H' a' K' A' : ℝ} (r : Trial P F Q' H' a' K' A' h)
    (time : r.t = p.t) (weight : ∀ᵐ z ∂P, 0 < r.w z → 0 < p.w z)
    (trim : ∀ᵐ z ∂P, z ∈ E → z ∈ r.cut) :
    ∀ᵐ z ∂P, 0 < r.w z → p₀ ≤ P[r.gate | F (r.t-h.toNNReal)] z := by
  have ie : Integrable (flag E) P := (integrable_const _).indicator (F.le _ _ me)
  have ir : Integrable r.gate P := (integrable_const _).indicator (F.le _ _ r.mc)
  have comp : flag E ≤ᵐ[P] r.gate := by
    filter_upwards [trim] with z hz
    by_cases he : z ∈ E
    · simp only [flag,Trial.gate,indicator_of_mem he,indicator_of_mem (hz he),le_refl]
    rw [flag,indicator_of_notMem he]
    exact indicator_nonneg (fun _ _ => zero_le_one) _
  rw [time]
  filter_upwards [hit,weight,condExp_mono (m:=F (p.t-h.toNNReal)) ie ir comp]
    with z h₁ h₂ h₃ hs
  exact (h₁ (h₂ hs)).trans h₃

#print axioms gate_trim
#print axioms coordinate_meas
#print axioms make_ticket
end DS5.Gate09
