import Unified.DotTakeover.G04Flow

open MeasureTheory Set Real
open scoped ENNReal NNReal
noncomputable section
namespace G04.Dual

/-- Each atom records its physical time, location and mark. -/
structure Hit where
  s : ℝ
  y : ℝ
  z : ℝ

def pay (h : ℝ → ℝ → ℝ) (k : ℝ → ℝ) (l : List Hit) : ℝ :=
  (l.map fun i => h i.s i.y * k i.z).sum

def one (_s _y : ℝ) : ℝ := 1

def weight (p : ℝ → ℝ) (s _y : ℝ) : ℝ := exp (-p s)

/-- Decomposition of the stopped mass equation into physical inter-jump
arcs. p is the mass immediately BEFORE time s. The terminal value M may
exceed L and a final atom at T belongs to the trace. -/
inductive Trace (ρ : Measure ℝ) (p : ℝ → ℝ) (c T M : ℝ) :
    ℝ → ℝ → List Hit → Prop
  | last {a m : ℝ} (ha : a ≤ T)
      (hp : ∀ s ∈ Ioc a T, p s = m - c * ρ.real (Ioc a s))
      (hm : M = m - c * ρ.real (Ioc a T)) : Trace ρ p c T M a m []
  | step {a m : ℝ} {i : Hit} {l : List Hit} (ha : a < i.s) (ht : i.s ≤ T)
      (hp : ∀ s ∈ Ioc a i.s, p s = m - c * ρ.real (Ioc a s))
      (tail : Trace ρ p c T M i.s (p i.s + i.z) l) :
      Trace ρ p c T M a m (i :: l)

namespace Trace
variable {ρ : Measure ℝ} [IsFiniteMeasure ρ] {p : ℝ → ℝ}
  {c T M a m : ℝ} {l : List Hit}

theorem balance (tr : Trace ρ p c T M a m l) :
    M = m - c * ρ.real (Ioc a T) + pay one id l := by
  induction tr with
  | last _ _ h => simpa [pay] using h
  | @step a m i l ha ht hp _ ih =>
    have hdis : Disjoint (Ioc a i.s) (Ioc i.s T) :=
      disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
    rw [← Ioc_union_Ioc_eq_Ioc ha.le ht, measureReal_union hdis measurableSet_Ioc]
    rw [hp _ ⟨ha,le_rfl⟩] at ih
    simp only [pay,one,List.map_cons,List.sum_cons,id_eq,one_mul] at ih ⊢
    linarith

theorem exponential [NullSingletonClass ρ] (tr : Trace ρ p c T M a m l)
    (hi : Integrable (fun s => exp (-p s)) ρ) :
    exp (-M) = exp (-m) + c * (∫ s in Ioc a T, exp (-p s) ∂ρ) -
      pay (weight p) loss l := by
  induction tr with
  | @last a m ha hp h =>
    rw [h,show pay (weight p) loss [] = 0 from rfl,sub_zero]
    exact Flow.piece (ρ:=ρ) (p:=p) ha c m hp
  | @step a m i l ha ht hp _ ih =>
    have hdis : Disjoint (Ioc a i.s) (Ioc i.s T) :=
      disjoint_left.mpr fun _ hx hy => hy.1.not_ge hx.2
    have eq := Flow.piece (ρ:=ρ) (p:=p) ha.le c m hp
    rw [← hp i.s ⟨ha,le_rfl⟩] at eq
    rw [← Ioc_union_Ioc_eq_Ioc ha.le ht, setIntegral_union hdis measurableSet_Ioc
        hi.integrableOn hi.integrableOn]
    rw [show -(p i.s + i.z) = -p i.s + -i.z by ring, Real.exp_add] at ih
    simp only [pay,weight,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    unfold loss
    linarith only [eq]
end Trace
end G04.Dual
#print axioms G04.Dual.Trace.balance
#print axioms G04.Dual.Trace.exponential
