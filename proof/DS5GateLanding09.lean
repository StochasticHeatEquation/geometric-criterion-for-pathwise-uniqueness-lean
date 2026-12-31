import DS5GateBefore09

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

def eligible (p : Trial P F Q H a K A h) (X : Paths.Process Ω)
    (Δ : Ω → State) (D : ClockRoot.Driver P F α) (k d B : ℝ) : Set Ω :=
  {z | 0 < p.w z ∧
       d*h^a ≤ total (Δ z) ∧ total (Δ z) ≤ A*h^a ∧
       Profile p.x k A h (Δ z) (X p.t z) ∧ |coordinate p D z| ≤ B}

def Landing (p : Trial P F Q H a K A h) (X : Paths.Process Ω)
    (Δ : Ω → State) (D : ClockRoot.Driver P F α) (k d B p₀ : ℝ) : Prop :=
  ∃ E : Set Ω, MeasurableSet[F p.t] E ∧
    (∀ᵐ z ∂P, z ∈ E → z ∈ eligible p X Δ D k d B) ∧
    ∀ᵐ z ∂P, 0 < p.w z → p₀ ≤ P[flag E | F (p.t-h.toNNReal)] z

theorem keep_eligible (hh : 0 < h) (hu : h ≤ 1) (lim : Limits q c M (M+1) d R e)
    (cap : cap09 d R e T ≤ A)
    (stat : Statistics p Δ q c M) :
    ∀ᵐ z ∂P, z ∈ active p →
      d ≤ (active p).indicator (exitMass h a Δ) z →
      (active p).indicator (exitMass h a Δ) z ≤ R →
      charge p D Δ z ≤ R/e → z ∉ bad p X k T →
      z ∈ eligible p X Δ D k d (Real.sqrt (R/e)) := by
  have ha := Real.rpow_pos_of_pos hh a
  unfold cap09 at cap
  have hr : R ≤ A := (le_max_left _ _).trans cap
  have hmax : max (R/e/d) T ≤ A := (le_max_right _ _).trans cap
  have he : R/e/d ≤ A := (le_max_left _ _).trans hmax
  have ht : T ≤ A := (le_max_right _ _).trans hmax
  have pa := lim.high.trans_le hr
  filter_upwards [stat.finite] with z hfin hs hlo hhi hcost hbad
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
  have sel : z ∈ eligible p X Δ D k d (Real.sqrt (R/e)) :=
    ⟨hs,lo,hi.trans (mul_le_mul_of_nonneg_right hr ha.le),hp,hZ⟩
  exact sel

theorem make_landing [F.IsRightContinuous] [F.IsComplete P]
    {μ : State} {v : Paths.Field Ω} {reg : Fixed α}
    (hq : 1 < q) (hb : 0 < b) (hb' : b < 1) (hn : 1 ≤ N) (hh : h = b^N)
    (lim : Limits q c M (M+1) d R e) (cap : cap09 d R e T ≤ A)
    (last : Last.{u} α γ b C T (d/R))
    (sol : SchemePath D reg.scheme γ μ X v)
    (screen : Screen p X (powerIndex α γ) L b C N)
    (stat : Statistics p Δ q c M)
    (snap : Snapshot p Δ) :
    Landing p X Δ D (powerIndex α γ) d (Real.sqrt (R/e)) ((d/R)/2) := by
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
  have ret := keep_eligible (X:=X) (D:=D) (k:=k) hp hu lim cap stat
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

theorem uniform_landing {c M : ℝ} (ad : RootAux.Admissible α γ) (hj : α*γ < q)
    (hq : q < α) (hb : 0 < b) (hb' : b < 1) (hc : 0 < C) (hm : 0 < c) (hm' : 0 ≤ M) :
    ∃ d A₀ K₀ p₀ : ℝ, 0 < d ∧ 0 < A₀ ∧ 0 < K₀ ∧ 0 < p₀ ∧
    ∀ (N : ℕ), 1 ≤ N → ∀ {h : ℝ}, h = b^N →
    ∀ {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {Q H K A L : ℝ} (p : Trial P F Q H (powerIndex α γ + 1/2) K A h)
      {μ : State} {X : Paths.Process Ω} {v : Paths.Field Ω}
      {D : ClockRoot.Driver P F α} {reg : Fixed α} {Δ : Ω → State},
      A₀ ≤ A →
      SchemePath D reg.scheme γ μ X v →
      Screen p X (powerIndex α γ) L b C N →
      Statistics p Δ q c M →
      Snapshot p Δ → Landing p X Δ D (powerIndex α γ) d K₀ p₀ := by
  have ha := zero_lt_one.trans ad.lower
  have j : 1 ≤ α*γ := by
    rw [mul_comm]
    exact (div_le_iff₀ ha).mp ad.power
  have hq' := j.trans_lt hj
  obtain ⟨d,R,e,lim⟩ := limits hq' hm hm' (show 0 ≤ M+1 by positivity)
  have pos := div_pos lim.low lim.high
  obtain ⟨T,_,last⟩ := choose_last.{u} ad hj hq hb hb' hc pos
  refine ⟨d,cap09 d R e T,Real.sqrt (R/e),(d/R)/2, lim.low,
    lim.high.trans_le (le_max_left _ _), Real.sqrt_pos.2 (div_pos lim.high lim.slope),
    half_pos pos,?_⟩
  intro n hn h hh Ω m P pr F rc fc Q H K A L p μ X v D reg Δ cap sol screen stat
  exact make_landing hq' hb hb' hn hh lim cap last sol screen stat

theorem landing_ticket {B p₀ : ℝ} (hd : 0 < d) (hh : 0 < h)
    (hit : Landing p X Δ D k d B p₀)
    (order : ∀ᵐ z ∂P, 0 < p.w z → X p.t (θ z) = X p.t z + Δ z) :
    Ticket p X θ Δ D k d B p₀ := by
  obtain ⟨E,me,sel,he⟩ := hit
  refine ⟨E,me,?_,he⟩
  filter_upwards [sel,order] with z hz ho hm
  have h := hz hm
  have hs : z ∈ selected p X θ Δ D k d B := ⟨h.1,ho h.1,h.2⟩
  exact ⟨hs,changed hd hh hs⟩

#print axioms keep_eligible
#print axioms make_landing
#print axioms uniform_landing
#print axioms landing_ticket
end DS5.Gate09
