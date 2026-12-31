import CMClip

/-! Discarding all but the first available point loses at most
a truncated multiple-point term and a q-tail. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified.Theory09
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {h s t : ℝ≥0} {B : Window a}
    {f : Ω × Point → ℝ}

open Unified.Local17.Zoom.Jump (markUnit)
variable {q R : ℝ} {x : ℝ}

def powerField (f : Ω × Point → ℝ) (q : ℝ) (p : Ω × Point) := f p ^ q

theorem only_atom {p : Point} {ν : Measure Point} (hp : first B p ν)
    (h1 : ν B.carrier = 1) : ν.restrict B.carrier = Measure.dirac p := by
  have hsub : {p} ⊆ B.carrier := singleton_subset_iff.mpr hp.2.1
  have h0 : ν (B.carrier \ {p}) = 0 := by
    rw [measure_diff hsub (measurableSet_singleton p).nullMeasurableSet
      (by rw [hp.2.2.2]; finiteness),h1,hp.2.2.2,tsub_self]
  have he : B.carrier =ᵐ[ν] ({p} : Set Point) := by
    have ht : ∀ᵐ q ∂ν, q ∉ B.carrier \ {p} := by
      rw [ae_iff]; simp only [not_not]; exact h0
    filter_upwards [ht] with q hq
    exact ⟨fun h => Classical.byContradiction fun hn => hq ⟨h,hn⟩,fun h => hsub h⟩
  rw [Measure.restrict_congr_set he,Measure.restrict_singleton,hp.2.2.2,one_smul]

theorem inside_integral {ν : Measure Point} {g : Point → ℝ}
    (hs : ∀ p, p ∉ B.carrier → g p = 0) :
    (∫ z, g z ∂ν) = ∫ z in B.carrier, g z ∂ν := by
  rw [← integral_indicator B.measurable]
  apply integral_congr_ae
  filter_upwards with p
  by_cases hp : p ∈ B.carrier
  · simp [hp]
  · simp [hp,hs p hp]

theorem shot_tail {ν : Measure Point} {g : Point → ℝ} {n : ℕ}
    (hn : ν B.carrier = n) (hn' : 1 < n)
    (hR : 0 < R) (hq : 1 < q)
    (hs : ∀ p, p ∉ B.carrier → g p = 0) (hg : ∀ p, 0 ≤ g p)
    (i1 : Integrable g ν) (i2 : Integrable (fun p => g p ^ q) ν) :
    (∫ z, g z ∂ν) ≤ R*((n:ℝ)^2-n) + R^(1-q) * (∫ z, g z ^ q ∂ν) := by
  have iR : Integrable (B.carrier.indicator (fun _ => R)) ν :=
    (integrable_indicator_iff B.measurable).mpr
      (integrableOn_const (by rw [hn]; finiteness))
  have i3 : Integrable (fun p => B.carrier.indicator (fun _ => R) p + R^(1-q)*g p ^ q) ν :=
    iR.add (i2.const_mul _)
  have hu := integral_mono i1 i3 (fun p => by
    by_cases hp : p ∈ B.carrier
    · rw [indicator_of_mem hp]
      exact DotCM.Mix.power_cut (hg p) hR hq
    · rw [indicator_of_notMem hp,hs p hp]
      positivity)
  rw [integral_add iR (i2.const_mul _),integral_const_mul,
    integral_indicator B.measurable,setIntegral_const,measureReal_def,hn,
    ENNReal.toReal_natCast,smul_eq_mul,mul_comm _ R] at hu
  exact hu.trans (add_le_add
    (mul_le_mul_of_nonneg_left (count_collision n hn') hR.le) le_rfl)

end DotCM.Gate
#check @DotCM.Gate.only_atom
#print axioms DotCM.Gate.only_atom
#check @DotCM.Gate.inside_integral
#print axioms DotCM.Gate.inside_integral
#check @DotCM.Gate.shot_tail
#print axioms DotCM.Gate.shot_tail
