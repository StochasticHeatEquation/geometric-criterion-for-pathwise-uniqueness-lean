import Unified.L15Boundary.TimedWalsh
import Unified.L15Boundary.WindowClock
import Unified.L15Boundary.CanonicalScale
import KilledDom45

/-! Construct the complete Trial and its OnWalsh proof using one actual
killed path, its càdlàg mass version and the physical free mass. -/
noncomputable section
open Unified.Theory10.Window
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.DotTakeover.L44 Unified.Local16.Strong Unified.Theory07.Killing
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart Group06.Disjoint
open SHEUnified.Group19.Killed (Right FixedPull)
open DS5.RealRows
open scoped NNReal ENNReal ProbabilityTheory
namespace SHEUnified.PairFive.Separate.Absolute
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 760
universe u
variable {Ω : Type u} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {W : WhiteNoise P F}
    {l v : ℝ≥0} {q H a K A h : ℝ} {J : ℕ}
    {p : Trial P F q H a K A h} {D : Set Ω} {ν : Ω → State} {M : ℝ≥0 → Ω → ℝ}

theorem interval_mart {Z V : ℝ≥0 → Ω → ℝ} (hm : Martingale Z (laterF F l) P)
    (eq : ∀ r ∈ Icc l v, V r =ᵐ[P] Z (r-l)) :
    Martingale (fun r : Icc l v => V r.val) (interval F l v) P := by
  refine mart_of_eq (V:=fun t => Z (t-l)) eq ?_ ?_
  · intro r hr
    have h := (hm.stronglyMeasurable (r-l)).measurable
    unfold laterF at h
    rw [Shift.const,add_tsub_cancel_of_le hr.1] at h
    exact h
  intro r t hr hrt _
  have h := hm.condExp_ae_eq (tsub_le_tsub_right hrt l)
  unfold laterF at h
  rw [Shift.const,add_tsub_cancel_of_le hr] at h
  exact h

theorem interval_local {V : ℝ≥0 → Ω → ℝ}
    (hm : Martingale (fun r : Icc l v => V r.val) (interval F l v) P) :
    LocalOn P F l v V := by
  refine ⟨fun _ _ => ⊤,monotone_const,
    fun n => (isLocalizingSequence_const_top F P).isStoppingTime n,
    fun _ _ => le_top,ae_of_all _ fun _ => Eventually.of_forall fun _ => le_top,?_⟩
  intro n
  have e : (fun r : Icc l v => stoppedProcess V (fun _ => ⊤) r.val) =
      (fun r : Icc l v => V r.val) := by
    funext r z
    exact stoppedProcess_eq_of_le le_top
  rwa [e]

def opening (p : Trial P F q H a K A h) (J : ℕ) (ν : Ω → State) (z : Ω) : State :=
  (ν z).restrict (window p.t p.x K q J p.t)

/-- Both laws in this record are outputs of the comparison theorems.
The only identification with the edited solution required here is
one *deterministic-time* equality for the unrestricted mass. -/
structure Evolution (W : WhiteNoise P F) (p : Trial P F q H a K A h) (J : ℕ)
    (ν : Ω → State) (M : ℝ≥0 → Ω → ℝ) where
  steps : List Unified.DotTakeover.L44.Stage
  cal : Calendar45
  c : ℝ≥0 → Ω → ℝ → ℝ
  u : ℝ≥0 → Ω → ℝ → ℝ
  w : ℝ≥0 → Ω → ℝ → ℝ
  X : ℝ≥0 → Ω → State
  Y : ℝ≥0 → Ω → State
  I : ℝ≥0 → Ω → ℝ
  killed : Checked45 P (laterF F p.t) (WhiteRead45 (Shift.white W p.t))
    (graph p.x K q J) steps (2-p.t) c u (opening p J ν) X cal
  free : Domination45 P (laterF F p.t) (WhiteRead45 (Shift.white W p.t))
    (2-p.t) c w ν X Y I
  link : ∀ t ≤ 2-p.t, M t =ᵐ[P] RegularizedBounds.mass Y t

structure Row (W : WhiteNoise P F) (p : Trial P F q H a K A h) (D : Set Ω)
    (J : ℕ) (ν : Ω → State) (M : ℝ≥0 → Ω → ℝ) where
  e : Evolution W p J ν M
  mesh : h = s J
  small : s J ≤ 1/8
  hk : 0 < K
  cut : MeasurableSet[F p.t] D
  known : Measurable[F p.t] ν
  cap : ∀ᵐ z ∂P, total (ν z) ≤ A*h^a

namespace Row
variable (d : Row W p D J ν M)

def origin : Origin Ω K q J :=
  ⟨p.t,p.x,p.tx,ν,fun r => d.e.X (r-p.t),d.hk,d.small⟩

def μ (r : ℝ≥0) := d.e.X (r-p.t)

def live (r : ℝ≥0) := regular45 d.e.X (2-p.t) (r-p.t)

/-- The test uses one continuous stochastic integral per terminal v,
and is not obtained by taking an uncountable union of exceptional sets. -/
def I (v : ℝ≥0) : ℝ≥0 → Ω → ℝ :=
  if h : v ∈ Icc p.t 2 then
    (d.e.killed.terminal (v-p.t) (tsub_le_tsub_right h.2 p.t)).choose
  else 0

theorem at_time (hv : v ∈ Icc p.t 2) :
    At45 P (laterF F p.t) (WhiteRead45 (Shift.white W p.t)) (graph p.x K q J)
      (2-p.t) d.e.c d.e.u (opening p J ν) d.e.X d.e.cal (v-p.t) (d.I v) := by
  rw [I,dif_pos hv]
  exact (d.e.killed.terminal (v-p.t) (tsub_le_tsub_right hv.2 p.t)).choose_spec

def test (v r : ℝ≥0) :=
  plus45 (opening p J ν) (d.e.cal.weight (v-p.t)) (d.I v) (r-p.t)

theorem test_mart (hv : v ∈ Icc p.t 2) :
    Martingale (fun r : Icc p.t v => d.test v r.val) (interval F p.t v) P :=
  interval_mart (d.at_time hv).law.mart (fun _ _ => EventuallyEq.rfl)

theorem support {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    ∀ᵐ z ∂P, (d.μ r z).toMeasure (d.origin.ball r)ᶜ = 0 := by
  filter_upwards [d.e.killed.supported (tsub_le_tsub_right hr.2 p.t)] with z hz
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hz] with y hy
  have e := fits_window hy p.t
  rw [add_tsub_cancel_of_le hr.1] at e
  exact fun h => h e

theorem version {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    ∀ᵐ z ∂P, d.live r z = total (d.μ r z) :=
  (d.e.killed.regular.version _ (tsub_le_tsub_right hr.2 p.t)).symm

theorem paired (hv : v ∈ Icc p.t 2) {r : ℝ≥0} (hr : r ∈ Icc p.t v) :
    ∀ᵐ z ∂P, d.test v r z =
      ∫ y, FarPair.survival Wiener coord d.origin.ball r v y ∂(d.μ r z).toMeasure := by
  have a := tsub_le_tsub_right hr.2 p.t
  have b := tsub_le_tsub_right hv.2 p.t
  refine ((d.at_time hv).survival _ a).trans ?_
  filter_upwards [d.e.killed.supported (a.trans b)] with z hz
  apply integral_congr_ae
  filter_upwards [hz] with y hy
  have e := transition a b hy
  rw [add_tsub_cancel_of_le hr.1,add_tsub_cancel_of_le hv.1] at e
  exact e

theorem right : Right P p.t 2 d.live := by
  refine ae_of_all _ fun z r _ => ?_
  have h := isRightContinuous_iff_continuousWithinAt_Ici.mp
    (d.e.killed.regular.cadlag z).isRightContinuous (r-p.t)
  have c : Continuous (fun u : ℝ≥0 => u-p.t) := by simp only [NNReal.sub_def]; fun_prop
  exact h.comp (f:=fun u : ℝ≥0 => u-p.t) (x:=r) (c.continuousWithinAt (x:=r) (s:=Icc p.t 2 ∩ Ioi r))
    (fun u hu => tsub_le_tsub_right (show r < u from hu.2).le p.t)

include d in
theorem integrable : Integrable (fun z => total (ν z)) P := by
  have mb := total_meas.comp (d.known.mono (F.le _) le_rfl)
  apply (integrable_const (μ:=P) (A*h^a)).mono' mb.aestronglyMeasurable
  filter_upwards [d.cap] with z hz
  change ‖total (ν z)‖ ≤ A*h^a
  rw [Real.norm_of_nonneg (show 0 ≤ total (ν z) from measureReal_nonneg)]
  exact hz

theorem free_mart :
    Martingale (freePath45 ν d.e.I) (laterF F p.t) P := by
  have known : Measurable[laterF F p.t 0] (fun z => total (ν z)) := by
    unfold laterF
    rw [Shift.const,add_zero]
    exact total_meas.comp d.known
  have start : Martingale (fun _ : ℝ≥0 => fun z => total (ν z)) (laterF F p.t) P := by
    have mb (r : ℝ≥0) : Measurable[laterF F p.t r] (fun z => total (ν z)) :=
      known.mono ((laterF F p.t).mono bot_le) le_rfl
    refine ⟨fun r => (mb r).stronglyMeasurable,?_⟩
    intro r t _
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable ((laterF F p.t).le r)
      (mb r).stronglyMeasurable d.integrable)
  exact start.add d.e.free.mart

theorem free_eq (t : ℝ≥0) (ht : t ≤ 2-p.t) :
    M t =ᵐ[P] freePath45 ν d.e.I t := (d.e.link t ht).trans (d.e.free.version t ht)

include d in
theorem free_cap : ∀ᵐ z ∂P, M (p.t-p.t) z ≤ A*h^a := by
  rw [tsub_self]
  have zero : d.e.I 0 =ᵐ[P] 0 := by
    obtain ⟨pp,ii,e⟩ := d.e.free.physical
    rw [e]
    exact ae_of_all _ fun z => by simp [(localIntegral_spec (Shift.white W p.t) pp ii).2.1]
  filter_upwards [d.free_eq 0 bot_le,zero,d.cap] with z e e0 b
  rw [e,freePath45,e0,Pi.zero_apply,add_zero]
  exact b

theorem dominated {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    d.live r ≤ᵐ[P] M (r-p.t) := by
  have le := tsub_le_tsub_right hr.2 p.t
  filter_upwards [d.e.free.simultaneous,d.free_eq _ le] with z h e
  rw [e]
  exact h.2 _ le

def trial : Trial P F q H a K A h where
  t := p.t
  x := p.x
  tx := p.tx
  J := d.origin.ball
  step := by
    intro r hr
    obtain ⟨b,hb,bd,eq⟩ := calendar_step (K:=K) (q:=q) (x:=p.x) d.small p.tx.1 r hr
    exact ⟨b,hb,(congrArg (fun e : ℝ => b-e) d.mesh).trans_le bd,eq⟩
  w := p.w
  wm := p.wm
  wb := p.wb
  cut := D
  mc := d.cut
  M := fun r => M (r-p.t)
  mart := interval_mart d.free_mart (fun _ hr => d.free_eq _ (tsub_le_tsub_right hr.2 p.t))
  mn := by
    intro r hr
    filter_upwards [d.dominated hr] with z hz
    exact (d.e.killed.regular.nonneg z (r-p.t)).trans hz
  exitBound := d.free_cap
  mass := d.live
  dom := fun _ hr => d.dominated hr
  X := d.test
  xm := fun _ hv r hr => ((d.test_mart hv).stronglyMeasurable ⟨r,hr⟩).measurable
  xn := by
    intro v hv
    filter_upwards [(d.at_time hv).simultaneous] with z hz r hr
    exact (hz.2 _ (tsub_le_tsub_right hr.2 p.t)).1
  loc := fun _ hv => interval_local (d.test_mart hv)
  endpoint := fun _ hv => (d.at_time hv).simultaneous.mono fun _ h => h.1
  bound := by
    intro v hv r hr
    filter_upwards [(d.at_time hv).simultaneous] with z hz
    exact (hz.2 _ (tsub_le_tsub_right hr.2 p.t)).2

/-- Identify L17's restricted path at each deterministic observation.
The probability-one event may depend on r. -/
theorem same_path {r : ℝ≥0} (hr : r ∈ Icc p.t 2) :
    ∀ᵐ z ∂P, (d.origin.ν r z).toMeasure = (d.μ r z).toMeasure := by
  by_cases e : r = p.t
  · subst r
    filter_upwards [d.e.killed.equation.initial] with z hx
    rw [μ,tsub_self,hx]
    exact d.origin.entry z
  filter_upwards [d.support hr] with z hz
  have er : r ≠ d.origin.t := e
  rw [Origin.ν,if_neg er,FiniteMeasure.restrict_measure_eq]
  exact Measure.restrict_eq_self_of_ae_mem (show ∀ᵐ y ∂(d.μ r z).toMeasure,
    y ∈ d.origin.ball r from ae_iff.mpr hz)

theorem first {δ : Ω → State} (e : ∀ᵐ z ∂P.restrict D, ν z = δ z) :
    FirstTest.{u,0} d.trial δ J := by
  refine ⟨window_dyadic p.t p.x K q J,PathR,inferInstance,Wiener,inferInstance,
    coord,d.origin.ν,d.origin.schedule,fun _ hr => ae_of_all _ (d.origin.support hr),?_,?_,?_⟩
  · intro r hr
    filter_upwards [d.version hr,d.same_path hr] with z hv hz
    rw [hz]
    exact hv
  · intro v hv r hr
    filter_upwards [d.paired hv hr,d.same_path (r:=r) ⟨hr.1,hr.2.trans hv.2⟩] with z h hz
    rw [hz]
    exact h
  filter_upwards [e] with z hz
  change (d.origin.ν d.origin.t z).toMeasure.restrict (d.origin.ball d.origin.t) =
    (δ z).toMeasure.restrict (d.origin.ball d.origin.t)
  have hδ : d.origin.δ z = δ z := hz
  rw [d.origin.entry,hδ]
  exact Measure.restrict_restrict_of_subset (Subset.rfl)

theorem killed : ∃ Ξ : Type, d.trial.KilledAt Ξ :=
  (d.first (δ:=ν) (ae_of_all _ fun _ => rfl)).killed

theorem source (v : ℝ≥0) (hv : v ∈ Icc p.t 2) :
    Source W p.t v d.origin.ball (d.test v) := by
  have h := d.at_time hv
  refine ⟨_,d.I v,fun z => Unified.Theory10.startRead (opening p J ν) (d.e.cal.weight (v-p.t)) z,
    h.physical,?_,?_,ae_of_all _ fun _ _ => rfl⟩
  · intro r z y hr
    simp [integrand45,hr]
  intro r z y hy
  exact h.support r z y (fun he => hy (fits_window he p.t))

theorem walsh (C : ℝ) (hq : 2 < q) (hh : 0 < h) :
    FarPair.OnWalsh (d.trial.label C hq d.hk hh (null_test _)) W :=
  stopped _ d.source

end Row

end SHEUnified.PairFive.Separate.Absolute
