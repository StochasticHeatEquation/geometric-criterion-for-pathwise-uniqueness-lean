import Unified.ManyLog.Profiles
import Unified.VisitPair.RescaleWindow

/- Translate only the readout of the very same probability space and
the very same pair of paths. In particular no joint law is reconstructed. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped NNReal ENNReal Topology
namespace Unified.VisitPair.ToMany
open Local16
attribute [local instance] Trial.ms Trial.prob Trial.complete Trial.right

universe w
variable {α γ : ℝ}

def trial (p : ManyLog.Ordinary.{w} α γ) (hp : p.unitStart) : Trial.{w} α γ where
  Ω := p.Ω
  P := p.P
  F := p.F
  d := p.input
  b := p.coef
  μ := p.base
  ν := p.inc
  supp := hp.1
  size := hp.2
  X := p.X
  Y := p.Y
  v := p.x
  v' := p.y
  x := p.upper
  y := p.lower

def ordinary (t : Trial.{w} α γ) : ManyLog.Ordinary.{w} α γ where
  Ω := t.Ω
  P := t.P
  F := t.F
  input := t.d
  coef := t.b
  base := t.μ
  inc := t.ν
  X := t.X
  Y := t.Y
  x := t.v
  y := t.v'
  upper := t.x
  lower := t.y
  order := (pair_of_paths (b:=t.b) t.x t.y).ord.mono (fun _ h s _ => h s)

theorem observe (p : ManyLog.Ordinary.{w} α γ) (s : ℝ≥0) (B : Set ℝ)
    {G : Set p.Ω} (hg : MeasurableSet G) :
    (∫ ω, G.indicator (fun z => mass B (delta (p.X s z) (p.Y s z))) ω ∂p.P) =
      ∫ ω in G, Z p.X p.Y s B ω ∂p.P := by
  rw [← integral_indicator hg]
  apply integral_congr_ae
  filter_upwards [(pair_of_paths (b:=p.coef) p.upper p.lower).ord] with ω h
  by_cases hω : ω ∈ G
  · rw [indicator_of_mem hω,indicator_of_mem hω]
    exact (diff_eq (h s) B).symm
  · rw [indicator_of_notMem hω,indicator_of_notMem hω]

theorem first_eq (p : ManyLog.Ordinary.{w} α γ) (W : ManyLog.Windows) :
    p.firstObs W = firstObs p.P p.X p.Y W.H W.C₀ W.first := by
  have a := pair_of_paths (b:=p.coef) p.upper p.lower
  have hg : MeasurableSet (firstEvent p.X p.Y W.H W.C₀ W.first) :=
    (measurableSet_le ((meas_heat W.H 0).comp ((a.ay 1).mono (p.F.le _) le_rfl))
      measurable_const).inter (measurableSet_le measurable_const
        ((meas_mass unit_meas).comp ((a.ax 1).mono (p.F.le _) le_rfl)))
  simp only [ManyLog.Ordinary.firstObs,ManyLog.Ordinary.upperAt,ManyLog.Ordinary.lowerAt,
    ManyLog.Ordinary.gap,show (1:ℝ).toNNReal = 1 by norm_num]
  exact observe p 1 unit hg

theorem second_eq (p : ManyLog.Ordinary.{w} α γ) (W : ManyLog.Windows) (v q : ℝ) :
    p.secondObs W v q = secondObs p.P p.X p.Y v.toNNReal W.R W.C₁ q := by
  have a := pair_of_paths (b:=p.coef) p.upper p.lower
  have my := (a.ay v.toNNReal).mono (p.F.le _) le_rfl
  have hg : MeasurableSet (secondEvent p.Y v.toNNReal W.R W.C₁ q) :=
    (measurableSet_le ((meas_mass (wide_meas W.R)).comp my) measurable_const).inter
      (measurableSet_le ((meas_heat 2 0).comp my) measurable_const)
  exact observe p v.toNNReal (core W.R) hg

variable {W : ManyLog.Windows}

theorem first_vanishes (one : FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀) :
    ManyLog.Vanishes (fun p : ManyLog.Ordinary.{w} α γ => p.origin W)
      (fun p => p.firstErr W) := by
  intro ζ hζ
  obtain ⟨δ,R,hδ,hR,h⟩ := one ζ hζ
  refine ⟨δ,R,hδ,hR,?_⟩
  intro p hp h₀
  have z := h (trial p h₀.1) hp h₀.2
  change |max 0 (W.first * total p.inc - p.firstObs W)| ≤ ζ
  rw [abs_of_nonneg (le_max_left _ _),first_eq]
  exact max_le hζ.le (sub_le_comm.mp z)

theorem second_vanishes (two : SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁)
    (v q : ℝ) (hv : v ∈ Icc (1:ℝ) 2) (hq : q ∈ Ioc (0:ℝ) 1) :
    ManyLog.Vanishes (fun p : ManyLog.Ordinary.{w} α γ => p.secondStart W)
      (fun p => p.secondErr W v q) := by
  have hs : v.toNNReal ∈ Icc (1:ℝ≥0) 2 := by
    have h₀ := (zero_le_one.trans hv.1)
    constructor
    · apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ h₀]
      exact_mod_cast hv.1
    · apply NNReal.coe_le_coe.mp
      rw [Real.coe_toNNReal _ h₀]
      exact_mod_cast hv.2
  let slot : Slot := (⟨v.toNNReal,hs⟩,⟨q,hq⟩)
  intro ζ hζ
  obtain ⟨δ,R,hδ,hR,h⟩ := two [slot] ζ hζ
  refine ⟨δ,R,hδ,hR,?_⟩
  intro p hp h₀
  have z := h (trial p h₀.1) hp slot List.mem_cons_self h₀.2
  change |max 0 (W.second*q*total p.inc - p.secondObs W v q)| ≤ ζ
  rw [abs_of_nonneg (le_max_left _ _),second_eq]
  exact max_le hζ.le (sub_le_comm.mp z)

/-- The independently supplied L37 short estimates are for physical
translated tests. The two visit estimates do not depend on those tests. -/
theorem errors (one : FirstWindow.{w} α γ W.H W.C₂ W.first W.C₀)
    (two : SecondWindow.{w} α γ W.H W.C₀ W.R W.second W.C₁)
    (sh : ∀ t r z : ℝ, 0 < t → 0 < r → 0 < z → ManyLog.Short.{w} α γ W t r z) :
    ManyLog.Errors.{w} α γ W :=
  ⟨sh,first_vanishes (W:=W) one,second_vanishes (W:=W) two⟩

end Unified.VisitPair.ToMany
