import L14Increment.Pull
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

open Unified.Mild SHEClosed.Conditional
variable {N : ℕ} {g : Test} {x u : Paths.Field Ω}

namespace Band
variable (J : Band a k α) (γ : ℝ) (N : ℕ)

def noise (v : Paths.Field Ω) (g : Test) :=
  Limit.lift (Limit.weight J.layer)
    (Limit.part (.power (α:=α)) γ g (Limit.slices v) k)

def turn (p : Control F) := adaptive a J.pos J.ord k N p.property
def difference (p : Control F) (x u : Paths.Field Ω) (g : Test) :=
  (J.turn N p).diff (J.noise γ x g) (J.noise γ u g)

omit m in
theorem noise_eq (v : Paths.Field Ω) (g : Test) (ω : Ω) (s : ℝ≥0) (y z : ℝ) :
    J.noise γ v g (ω,s,y,z) =
      g (s,y) * amp α γ k y (v s ω y) * Limit.weight J.layer z := by
  simp only [noise,Limit.lift,Limit.part,Limit.slices,Real.toNNReal_coe,amp]


variable {γ N} {p : Control F}

def Aligned (γ : ℝ) (N : ℕ) (k : ℕ) (α : ℝ) (p : Control F)
    (x u : Paths.Field Ω) (ω : Ω) : Prop :=
  (∀ t y, p.val t ω y = ratio α γ k u t ω y (x t ω y)) ∧
  (∀ t : ℝ≥0, 0 < t → t ≤ N → ∀ y, u t ω y ≤ x t ω y)

def size (_J : Band a k α) (γ : ℝ) (g : Test) (v : Paths.Field Ω) (ω : Ω) (s : ℝ≥0) (y : ℝ) :=
  g (s,y) * amp α γ k y (v s ω y)

theorem align {ω : Ω} (h : Limit.Admissible α γ) (hn : ∀ z, 0 ≤ g z)
    (ht : Limit.Within N g) (e : Aligned γ N k α p x u ω) (s : ℝ≥0) (y z : ℝ) :
    let H := (J.turn N p).pull (J.noise γ x g) (ω,s,y,z) - J.noise γ u g (ω,s,y,z)
    H = J.layer.S.indicator
      (J.inc (J.size γ g x ω s y) (J.size γ g u ω s y)) z ∧ 0 ≤ H := by
  intro H
  let A := amp α γ k y (x s ω y)
  let B := amp α γ k y (u s ω y)
  have eq : H = g (s,y) * A * Limit.weight J.layer (cell a J.lo J.hi k
      (p.val s ω y) N s y z) - g (s,y) * B * Limit.weight J.layer z := by
    change J.noise γ x g (ω,s,y,cell a J.lo J.hi k (p.val s ω y) N s y z) - _ = _
    rw [noise_eq,noise_eq]
  rw [eq]
  by_cases hs : s ∈ Ioo 0 (N:ℝ≥0)
  · by_cases hy : |y| ≤ k
    · have hz := And.intro hs.2.le hy
      rw [cell,ite_eq_left hz,e.1]
      change g (s,y) * A * Limit.weight J.layer (J.shift A B z) - g (s,y) * B *
        Limit.weight J.layer z = J.layer.S.indicator (J.inc (g (s,y)*A) (g (s,y)*B)) z ∧
        0 ≤ g (s,y) * A * Limit.weight J.layer (J.shift A B z) - g (s,y) * B * Limit.weight J.layer z
      have keep : J.shift A B z ∈ J.layer.S ↔ z ∈ J.layer.S := J.stays z _
      by_cases b : z ∈ J.layer.S
      · have bp : 0 ≤ B := ENNReal.toReal_nonneg
        have l : B ≤ A := amp_mono α h.pos.le _ (e.2 s hs.1 hs.2.le y)
        rw [Limit.weight,indicator_of_mem b,indicator_of_mem (keep.mpr b),
          indicator_of_mem b,J.inc_mul]
        have id : g (s,y)*A * J.layer.tag (J.shift A B z) - g (s,y)*B * J.layer.tag z =
            g (s,y) * J.inc A B z := by unfold inc; ring
        exact ⟨id,(mul_nonneg (hn (s,y)) (J.inc_nonneg (zero_lt_one.trans h.lower) bp l b)).trans id.ge⟩
      simp only [Limit.weight,indicator_of_notMem b,indicator_of_notMem (mt keep.mp b),
        mul_zero,sub_zero,le_refl,true_and]
    simp [size,A,B,amp,SHEClosed.Conditional.coefficient,hy,inc,indicator]
  have zt : g (s,y) = 0 := ht (s,y) hs
  simp [zt,size,inc,indicator]

end Band

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.noise_eq
#print axioms SHEUnified.L14Increment.Band.align
