import L43L17.Simultaneous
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


variable {l t : ℝ≥0} {f : ℝ≥0 × ℝ → ℝ}
    {G : ℝ≥0 → Ω → ℝ → ℝ} [F.IsRightContinuous]

open SHEUnified.PairFive.Repair
open Unified.Theory07.Killing (s_pos)

/-- Versions of the two readings of *one* origin.  In particular the time
argument of the mass is the same as in the survival integral. -/
structure Versions (P : Measure Ω) (F : Filtration ℝ≥0 m) (p : Origin Ω K q j) where
  amount : ℝ≥0 → Ω → ℝ
  pairing : ℝ≥0 → ℝ≥0 → Ω → ℝ
  mass_eq : ∀ r ∈ Icc p.t 2, amount r =ᵐ[P] p.mass r
  test_eq : ∀ v ∈ Icc p.t 2, ∀ r ∈ Icc p.t v, pairing v r =ᵐ[P] p.test v r
  mass_right : ∀ᵐ z ∂P, IsRightContinuousOn (fun r => amount r z) (Icc p.t 2)
  test_right : ∀ v ∈ Icc p.t 2, ∀ᵐ z ∂P,
    IsRightContinuousOn (fun r => pairing v r z) (Icc p.t v)
  positive : ∀ v ∈ Icc p.t 2, ∀ᵐ z ∂P, ∀ r ∈ Icc p.t v, 0 ≤ pairing v r z
  mart : ∀ v ∈ Icc p.t 2,
    Martingale (fun r : Icc p.t v => pairing v r.val) (interval F p.t v) P

omit [F.IsRightContinuous] in
theorem versions
    (g : Scheduled (after F p.t) P (sealed p) steps (2-p.t) E B u b (initial p) X Y)
    (hm : Signed43.MassLaw P (after F p.t) R (sealed p) steps (2-p.t) d u (initial p) X) :
    ∃ V : Versions P F (roll p X), V.amount = fun r => regular45 X (2-p.t) (r-p.t) := by
  obtain ⟨hreg,hver⟩ := read_regular g hm
  obtain ⟨A,_,_,_,_,therm⟩ := hm
  have each (v : ℝ≥0) : ∃ J, v ∈ Icc p.t 2 →
      At45 P (after F p.t) R (sealed p) (2-p.t) d u (initial p) X A (v-p.t) J := by
    by_cases hv : v ∈ Icc p.t 2
    · obtain ⟨J,hJ,_⟩ := (therm (v-p.t) (tsub_le_tsub_right hv.2 p.t)).2
      exact ⟨J,fun _ => hJ⟩
    · exact ⟨0,fun e => (hv e).elim⟩
  choose J hj using each
  refine ⟨⟨fun r => regular45 X (2-p.t) (r-p.t),
    fun v r => plus45 (initial p) (A.weight (v-p.t)) (J v) (r-p.t),
    fun _ hr => (hver _ hr).symm,?_,ae_of_all _ fun z => right_shift (hreg z),?_,?_,?_⟩,rfl⟩
  · intro v hv r hr
    exact ((hj v hv).survival _ (tsub_le_tsub_right hr.2 p.t)).trans (read_test g hv hr).symm
  · intro v hv
    exact (hj v hv).law.cadlag.mono fun _ hz => right_shift hz
  · intro v hv
    filter_upwards [(hj v hv).simultaneous] with z hz r hr
    exact (hz.2 _ (tsub_le_tsub_right hr.2 p.t)).1
  · exact fun v hv => back (hj v hv).law.mart

variable {A₀ : ℝ} (V : Versions P F p) (z : Stopped P F p H a A₀)

/-- Keep the original physical site, weight, cut, full martingale and window.
Only the mass and backward readings are taken in their regular versions. -/
def version_trial : Trial P F q H a K A₀ (Unified.Theory07.Killing.s j) where
  t := p.t
  x := p.x
  tx := p.tx
  J := p.ball
  step := z.trial.step
  w := z.w
  wm := z.wm
  wb := z.wb
  cut := z.cut
  mc := z.mc
  M := z.M
  mart := z.mart
  mn := z.mn
  exitBound := z.exitBound
  mass := V.amount
  dom := by
    intro r hr
    filter_upwards [V.mass_eq r hr,z.dom r hr] with w he h
    exact he.trans_le h
  X := V.pairing
  xm := fun v hv r hr => ((V.mart v hv).stronglyAdapted ⟨r,hr⟩).measurable
  xn := V.positive
  loc := fun v hv => local_of_martingale hv.1 (V.mart v hv)
  endpoint := by
    intro v hv
    filter_upwards [V.test_eq v hv v ⟨hv.1,le_rfl⟩,V.mass_eq v hv] with w he h
    exact he.trans ((p.endpoint hv w).trans h.symm)
  bound := by
    intro v hv r hr
    filter_upwards [V.test_eq v hv r hr,V.mass_eq r ⟨hr.1,hr.2.trans hv.2⟩] with w he h
    exact (he.trans_le (p.bound r v w)).trans_eq h.symm

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem version_killed : (version_trial V z).KilledAt PathR :=
  ⟨inferInstance,Wiener,inferInstance,coord,p.ν,p.schedule,
    fun _ hr => ae_of_all _ (p.support hr),V.mass_eq,V.test_eq⟩

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem version_right : ∀ᵐ w ∂P, IsRightContinuousOn
    (fun r => (version_trial V z).mass r w) (Icc p.t 2) :=
  V.mass_right

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
theorem version_start : (version_trial V z).X 2 p.t =ᵐ[P]
    fun w => ∫ y, FarPair.survival Wiener coord p.ball p.t 2 y
      ∂((p.δ w).toMeasure.restrict (p.ball p.t)) := by
  filter_upwards [V.test_eq 2 ⟨p.time,le_rfl⟩ p.t ⟨le_rfl,p.time⟩] with w he
  change V.pairing 2 p.t w = _
  rw [he,Origin.test,p.entry]

end DS5.RealRows.Same43
