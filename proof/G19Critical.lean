import G19EdgeFamilies
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

open SHEClosed.Actual.Limit Slab
open scoped CompactlySupported
attribute [local instance] batch_metric
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous]
    {u : Paths.Field Ω} {v : ℕ → Paths.Field Ω} {U : Paths.Process Ω}
    {μ δ : FiniteMeasure ℝ} {a : Stable.Index} {γ : ℝ}


open Unified.Local17.Physical
variable {Z : Paths.Process Ω} {z : Paths.Field Ω}

theorem critical_coefficient {α : ℝ} (ha : 0 < α) (u z : Paths.Field Ω)
    (t : ℝ≥0) (w : Ω) (x : ℝ) :
    (source α (1/α) u z t w x : ℝ) = (z t w x : ℝ)^(1/α) := by
  have h : (source α (1/α) u z t w x : ℝ)^α = (z t w x : ℝ) := by
    rw [source,(coefficient_exact ha le_rfl _ _).1,mul_one_div_cancel ha.ne',
      Real.rpow_one,Real.rpow_one,add_sub_cancel_left]
  have e := congrArg (fun y : ℝ => y^(α⁻¹)) h
  simpa only [one_div,Real.rpow_rpow_inv (NNReal.coe_nonneg _) ha.ne'] using e

theorem white_critical_increment {W B : WhiteNoise P F}
    (hu : Gaussian.WeakSolution W (1/2) μ U u) (hz : Gaussian.WeakSolution B (1/2) δ Z z)
    :
    ∃ pg : Paths.PredictableField F.predictable (source 2 (1/2) u z),
      ∀ f, ∀ hf : Gaussian.IsTest f, Gaussian.WeakIdentity B 1 δ Z (source 2 (1/2) u z) pg f hf := by
  have pg := (local_source (by norm_num : (1:ℝ)<2) le_rfl hu.admissible.1 hu.admissible.2
    (raw_inputs (by norm_num) le_rfl hu.admissible.1 hu.admissible.2 hu.paths.predictable
      (white_local_full hu)) hz.paths.predictable (white_local_full hz)).predictable
  refine ⟨pg,?_⟩
  intro f hf
  obtain ⟨intg,l,h⟩ := hz.equation f hf
  let g := fun p : ℝ≥0 × ℝ => f p.2
  have eg : Gaussian.integrand (1/2) z g = Gaussian.integrand 1 (source 2 (1/2) u z) g := by
    funext t w x
    simp only [Gaussian.integrand,Real.rpow_one,
      critical_coefficient (by norm_num : (0:ℝ)<2) u z]
  have mg : Measurable g := hf.1.continuous.measurable.comp measurable_snd
  obtain ⟨l',e⟩ := integral_identical B eg
    (Gaussian.predictable_integrand hz.paths.predictable (1/2) mg)
    (Gaussian.predictable_integrand pg 1 mg) l
  refine ⟨intg,l',?_⟩
  rw [←e]
  exact h

theorem marked_critical_increment {B : MarkedPRM a P F}
    (hz : LocalWeakSolution B (1/a.val) δ Z z) :
    ∀ f, Gaussian.IsTest f → LocalIdentity B 1 δ Z (source a.val (1/a.val) u z) f := by
  intro f hf
  obtain ⟨intg,I,h,h'⟩ := hz.equation f hf
  have e : (fun p : Ω × Point => markField 1 (source a.val (1/a.val) u z) f p.1 p.2) =
      (fun p : Ω × Point => markField (1/a.val) z f p.1 p.2) := by
    funext p
    simp only [markField,Real.rpow_one,critical_coefficient (zero_lt_one.trans a.property.1) u z]
  refine ⟨intg,I,?_,h'⟩
  rw [e]
  exact h


theorem stable_critical_pair {D B : MarkedPRM a P F} (p : markedPair D B)
    (hu : LocalWeakSolution D (1/a.val) μ U u) (hz : LocalWeakSolution B (1/a.val) δ Z z) :
    ∃ A : MarkedPRM a P F,
      A.N = scaledSum D B (leftWeight a.val (1/a.val) u z) (rightWeight a.val (1/a.val) u z) ∧
      MarkedOutput D B A (1/a.val) μ δ U Z u z :=
  stable_from_increment p hu hz.paths (marked_critical_increment hz)

theorem stable_critical (a : Stable.Index) :
    FullCouplings.{0} (some a) (1/a.val) := by
  intro μ δ
  have h : 1/a.val < 1 := (div_lt_one (zero_lt_one.trans a.property.1)).mpr a.property.1
  obtain ⟨Λ,l,R,hR,H,hc,hr,D,X,v,hx,_⟩ := Series.stable_ordered_power
    (fun i : Bool => if i then δ else μ) a le_rfl h
  obtain ⟨D',B,e,g,_,_,p⟩ := marked_copy D
  have hu : LocalWeakSolution D (1/a.val) μ (X false) (v false) := (hx false).1
  have hz : LocalWeakSolution D (1/a.val) δ (X true) (v true) := (hx true).1
  have firstU := retained_marked (first_retains R H) e hu
  have secondZ := retained_marked (second_retains R H) g hz
  obtain ⟨A,_,out⟩ := stable_critical_pair p firstU secondZ
  exact ⟨{ Ω := Twice R, P := twice R, F := productF R H,
           U := process (first R) (X false), V := process (second R) (X true),
           u := Inclusion.field (first R) (v false), v := Inclusion.field (second R) (v true),
           actual := ⟨D',B,A,out⟩ }⟩

def stable_critical_family (a : Stable.Index) : OrderedWeakFamily.{0} (some a) (1/a.val) :=
  family (stable_critical a)

end SHEUnified.Group19.Triangle
end

#check @SHEUnified.Group19.Triangle.critical_coefficient
#print axioms SHEUnified.Group19.Triangle.critical_coefficient
#check @SHEUnified.Group19.Triangle.white_critical_increment
#print axioms SHEUnified.Group19.Triangle.white_critical_increment
#check @SHEUnified.Group19.Triangle.marked_critical_increment
#print axioms SHEUnified.Group19.Triangle.marked_critical_increment
#check @SHEUnified.Group19.Triangle.stable_critical_pair
#print axioms SHEUnified.Group19.Triangle.stable_critical_pair
#check @SHEUnified.Group19.Triangle.stable_critical
#print axioms SHEUnified.Group19.Triangle.stable_critical
#check @SHEUnified.Group19.Triangle.stable_critical_family
#print axioms SHEUnified.Group19.Triangle.stable_critical_family

