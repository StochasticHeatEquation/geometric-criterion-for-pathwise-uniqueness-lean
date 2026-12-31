import Unified.DotTakeover.Survival.G19Read

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified CriticalGeometry
open scoped NNReal ENNReal Topology

noncomputable section
namespace SHEUnified.Group19
universe v

open scoped Pointwise
open Unified.Theory03 Unified.Theory03.Forward
local notation "FM" => FiniteMeasure ℝ

variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : Paths.Process Ω} {μ : FM} {s t r R : ℝ}
    {J A : Set ℝ}

open Unified.Resolve

/-- All preterminal times are covered on the same set of paths. -/
def HeatRight (P : Measure Ω) (X : Paths.Process Ω) : Prop :=
  ∀ᵐ w ∂P, ∀ (t : ℝ) (A : Set ℝ), volume A ≠ ∞ → ∀ s : ℝ, 0 ≤ s → s < t →
    Tendsto (fun u => heatAt X t A u w) (𝓝[>] s) (𝓝 (heatAt X t A s w))

theorem heat_right (h : ∀ᵐ w ∂P, IsCadlag (fun s => X s w)) : HeatRight P X := by
  filter_upwards [h] with w hw
  intro t A fin s hs ht
  let ν : FM := ⟨volume.restrict A, isFiniteMeasure_restrict.mpr fin⟩
  let d := (t-s)/2
  have hd : 0 < d := half_pos (sub_pos.mpr ht)
  let f := Local18.windowProbe ν hd (show (0:ℝ) < 1 by norm_num)
  let Y := fun u : ℝ≥0 => (f.flow (t-d-u)).test (X u w)
  have hy : IsCadlag Y := Local18.flow_cadlag f (t-d) hw
  have eq (u : ℝ) (hu : 0 ≤ u) (ut : u < t-d) :
      Y u.toNNReal = Real.exp (-(heatAt X t A u w)) := by
    have hp := sub_pos.mpr ut
    unfold Y f
    rw [Real.coe_toNNReal _ hu]
    simp only [Probe.test,Gaussian.pair,Local18.probe_evolve ν hd zero_lt_one hp,
      show t-d-u+d = t-u by ring, one_mul]
    rfl
  have lt : s < t-d := by unfold d; linarith
  have tr : Tendsto Real.toNNReal (𝓝[>] s) (𝓝[>] s.toNNReal) := by
    refine tendsto_nhdsWithin_iff.mpr
      ⟨(continuous_real_toNNReal.tendsto s).mono_left nhdsWithin_le_nhds, ?_⟩
    filter_upwards [self_mem_nhdsWithin] with u hu
    change s.toNNReal < u.toNNReal
    rwa [Real.lt_toNNReal_iff_coe_lt, Real.coe_toNNReal _ hs]
  have l : Tendsto (fun u : ℝ => Y u.toNNReal) (𝓝[>] s) (𝓝 (Y s.toNNReal)) :=
    (show Tendsto Y (𝓝[>] s.toNNReal) (𝓝 (Y s.toNNReal)) from hy.isRightContinuous _).comp tr
  rw [eq s hs lt] at l
  have g := (l.log (Real.exp_pos _).ne').neg
  rw [Real.log_exp,neg_neg] at g
  refine g.congr' ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds lt)]
    with u hu ut
  change -Real.log (Y u.toNNReal) = _
  rw [eq u (hs.trans (le_of_lt hu)) ut, Real.log_exp, neg_neg]

def ReadPaths (P : Measure Ω) (F : Filtration ℝ≥0 m) (X : Paths.Process Ω) (μ : FM) : Prop :=
  ReadingLaw P F X μ ∧ HeatRight P X

theorem power_paths [F.IsRightContinuous] [F.IsComplete P] {u : Paths.Field Ω}
    {K : Local17.Physical.Law} {α γ : ℝ} (sol : Theory15.BoundaryPower P F μ X u K α γ) :
    ReadPaths P F X μ := ⟨(power_readings sol).1,heat_right (power_readings sol).2⟩

theorem add_pair (ν δ : FM) (ht : 0 < t) (A : Set ℝ) :
    gapPair (ν + δ) t A = gapPair ν t A + gapPair δ t A :=
  integral_add_measure (power_heat_integrable ν ht A) (power_heat_integrable δ ht A)

theorem diff_paths {U Z : Paths.Process Ω} {ν δ : FM} (top : ReadPaths P F X (ν+δ))
    (bot : ReadPaths P F U ν) (ad : Adapted F Z)
    (split : ∀ᵐ w ∂P, ∀ t, X t w = U t w + Z t w) : ReadPaths P F Z δ := by
  have hd (s t : ℝ) (st : s < t) (A : Set ℝ) :
      heatAt X t A s - heatAt U t A s =ᵐ[P] heatAt Z t A s := by
    filter_upwards [split] with w e
    simp only [Pi.sub_apply,heatAt,e,add_pair _ _ (sub_pos.mpr st),add_sub_cancel_left]
  have ed (t : ℝ) (A : Set ℝ) : endRead X t A - endRead U t A =ᵐ[P] endRead Z t A := by
    filter_upwards [split] with w e
    simp only [Pi.sub_apply,endRead,e,FiniteMeasure.toMeasure_add]
    rw [measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _),
      add_sub_cancel_left]
  refine ⟨⟨ad,?_,?_,?_,?_⟩,?_⟩
  · intro t ht A
    filter_upwards [top.1.seed t ht A,bot.1.seed t ht A,split] with w x y e
    rw [e 0,add_pair _ _ ht,add_pair _ _ ht,y] at x
    exact add_left_cancel x
  · intro t ht A ha
    exact ((top.1.terminal t ht A ha).sub (bot.1.terminal t ht A ha)).congr (ed t A)
  · intro s t hs st A ha
    exact ((top.1.current s t hs st A ha).sub (bot.1.current s t hs st A ha)).congr (hd s t st A)
  · intro s t hs st A ha E me
    rw [← integral_congr_ae (ae_restrict_of_ae (hd s t st A)),
      ← integral_congr_ae (ae_restrict_of_ae (ed t A)),
      integral_sub' (top.1.current s t hs st A ha).integrableOn
        (bot.1.current s t hs st A ha).integrableOn,
      integral_sub' (top.1.terminal t (hs.trans_lt st) A ha).integrableOn
        (bot.1.terminal t (hs.trans_lt st) A ha).integrableOn,
      top.1.mean s t hs st A ha E me,bot.1.mean s t hs st A ha E me]
  filter_upwards [top.2,bot.2,split] with w x y e
  intro t A fin s hs st
  have l := (x t A fin s hs st).sub (y t A fin s hs st)
  have sub (u : ℝ) (ut : u < t) :
      heatAt X t A u w - heatAt U t A u w = heatAt Z t A u w := by
    rw [heatAt,heatAt,heatAt,e,add_pair _ _ (sub_pos.mpr ut),add_sub_cancel_left]
  rw [sub s st] at l
  refine l.congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds st)] with u hu
  exact sub u hu

open Unified.Local17.Physical

theorem zero_readings (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m) :
    ReadPaths P F (0 : Paths.Process Ω) 0 := by
  have z (t : ℝ) (A : Set ℝ) (s : ℝ) : heatAt (0 : Paths.Process Ω) t A s = 0 := by
    funext w
    change gapPair 0 (t-s) A = 0
    simp [gapPair]
  have e (t : ℝ) (A : Set ℝ) : endRead (0 : Paths.Process Ω) t A = 0 := by
    funext w
    change (0 : Measure ℝ).real A = 0
    simp [Measure.real]
  refine ⟨⟨fun _ => measurable_const,fun _ _ _ => ae_of_all _ fun _ => rfl,
    fun t _ A _ => by rw [e]; exact integrable_zero _ _ _,
    fun s t _ _ A _ => by rw [z]; exact integrable_zero _ _ _,?_⟩,?_⟩
  · intro s t _ _ A _ E _
    rw [z,e]
  exact ae_of_all _ fun w t A _ s _ _ => by simp only [z]; exact tendsto_const_nhds

theorem ordered_readings [F.IsRightContinuous] [F.IsComplete P] {i : Option Stable.Index}
    {γ : ℝ} (h : orderedWeak i γ P F μ X) : ReadPaths P F X μ := by
  cases i with
  | none =>
    obtain ⟨W,u,sol⟩ := h
    exact power_paths (K:=Shift.whiteKernel.{v} sol.admissible) (α:=2) (γ:=γ) (u:=u)
      (Or.inl ⟨W,sol,rfl,rfl⟩)
  | some a =>
    obtain ⟨D,u,sol⟩ := h
    exact power_paths (K:=Shift.jumpKernel.{v} (b:=a) sol.admissible) (α:=a.val) (γ:=γ) (u:=u)
      (Or.inr ⟨a,D,sol,rfl,rfl⟩)

/-- No independence of the two drivers or identification of Z as a power
solution is needed for the first moments and right continuity. -/
theorem difference_readings {i : Option Stable.Index} {γ : ℝ} {ν δ : FM}
    (w : OrderedWeakPair.{v} i γ ν δ) :
    letI := w.m
    ReadPaths w.P w.F w.Z δ := by
  letI := w.m
  letI := w.pr
  letI := w.rc
  letI := w.ic
  have hU : ReadPaths w.P w.F w.U ν := by
    rcases w.lower with ⟨_,h⟩|⟨h,e⟩
    · exact ordered_readings h
    exact (congrArg₂ (ReadPaths w.P w.F) e h).mpr (zero_readings w.P w.F)
  exact diff_paths (ordered_readings w.upper) hU w.adapted w.split

end SHEUnified.Group19
end

#check @SHEUnified.Group19.HeatRight
#print axioms SHEUnified.Group19.HeatRight
#check @SHEUnified.Group19.heat_right
#print axioms SHEUnified.Group19.heat_right
#check @SHEUnified.Group19.ReadPaths
#print axioms SHEUnified.Group19.ReadPaths
#check @SHEUnified.Group19.power_paths
#print axioms SHEUnified.Group19.power_paths
#check @SHEUnified.Group19.add_pair
#print axioms SHEUnified.Group19.add_pair
#check @SHEUnified.Group19.diff_paths
#print axioms SHEUnified.Group19.diff_paths
#check @SHEUnified.Group19.zero_readings
#print axioms SHEUnified.Group19.zero_readings
#check @SHEUnified.Group19.ordered_readings
#print axioms SHEUnified.Group19.ordered_readings
#check @SHEUnified.Group19.difference_readings
#print axioms SHEUnified.Group19.difference_readings
#check @Unified.Local17.Physical.OrderedWeakPair
#print axioms Unified.Local17.Physical.OrderedWeakPair
#check @Unified.Local18.flow_cadlag
#print axioms Unified.Local18.flow_cadlag
#check @Unified.Local18.probe_evolve
#print axioms Unified.Local18.probe_evolve
