import JointTransport.Martingale
import JointTransport.Transfer

/- The same marked random measure permits different count versions on
different null sets. The two original fields and the filtration are kept. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem
open scoped ENNReal NNReal Topology
namespace Unified.JointTransport.Rigidity
open Local17 Local17.Physical

universe v
attribute [local instance] Pair.m Pair.pr Pair.rc Pair.ic
variable {i : Option Stable.Index} {γ L k ρ t s : ℝ} {Φ : FM → ℝ} {G : Measure ℝ → ℝ}

open Stable Gaussian Couple Local16.Strong
variable {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {a : Stable.Index} {W V : WhiteNoise P F} {D J : Stable.MarkedPRM a P F}
    {μ ν : FM} {X U : Paths.Process Ω} {u v₀ : Paths.Field Ω}

theorem marked_solution_same_measure (h : Stable.LocalSolution J γ ν U v₀)
    (hn : J.N =ᵐ[P] D.N) : Stable.LocalSolution D γ ν U v₀ := by
  have hw : MarkWeak J (powerCoeff γ) ν U v₀ :=
    ⟨h.paths.weakData,(jump_power.mp h).2.2.equation⟩
  have counts (A : Stable.Window a) : J.count A =ᵐ[P] D.count A := by
    filter_upwards [hn,J.version A,D.version A] with w he hj hd
    rw [he,hd] at hj
    exact_mod_cast hj.symm
  have hh : MarkWeak D (powerCoeff γ) ν U v₀ :=
    hw.pull (D:=D) (MeasurePreserving.id P) (fun _ => measurable_id) counts
  apply (SHEClosed.Actual.Regularity.stable_iff h.nonzero).mpr
  refine ⟨h.admissible,hh.paths,fun f hf => ?_⟩
  obtain ⟨I,hI,he⟩ := hh.equation f hf
  exact ⟨he.exists.choose_spec.1,I,hI,he.mono fun _ hw' => hw'.2⟩

theorem white_solution_same_values (h : Gaussian.Solution V γ ν U v₀)
    (hn : ∀ A, V.value A =ᵐ[P] W.value A) : Gaussian.Solution W γ ν U v₀ := by
  have hw : WhiteWeak V (powerCoeff γ) ν U v₀ :=
    ⟨h.paths.weakData,(white_power.mp h).2.2.equation⟩
  have hh : WhiteWeak W (powerCoeff γ) ν U v₀ :=
    hw.pull (W:=W) (MeasurePreserving.id P) (fun _ => measurable_id) hn
  apply (SHEClosed.Actual.Regularity.gaussian_iff h.nonzero).mpr
  refine ⟨h.admissible,hh.paths,fun f hf => ?_⟩
  obtain ⟨_,hl,he⟩ := hh.equation f hf
  exact ⟨he.exists.choose_spec.1,hl,he.mono fun _ hw' => hw'.2⟩

def Pair.of_white (hμ : inBox L μ) (hν : inBox L ν)
    (hx : Gaussian.Solution W γ μ X u) (hy : Gaussian.Solution V γ ν U v₀)
    (hn : ∀ A, V.value A =ᵐ[P] W.value A) : Pair.{v} none γ L where
  Ω := Ω
  P := P
  F := F
  μ := μ
  ν := ν
  left := hμ
  right := hν
  X := X
  U := U
  u := u
  v := v₀
  common := ⟨W,hx,white_solution_same_values hy hn⟩

def Pair.of_marked (hμ : inBox L μ) (hν : inBox L ν)
    (hx : Stable.LocalSolution D γ μ X u) (hy : Stable.LocalSolution J γ ν U v₀)
    (hn : J.N =ᵐ[P] D.N) : Pair.{v} (some a) γ L where
  Ω := Ω
  P := P
  F := F
  μ := μ
  ν := ν
  left := hμ
  right := hν
  X := X
  U := U
  u := u
  v := v₀
  common := ⟨D,hx,marked_solution_same_measure hy hn⟩

end Unified.JointTransport.Rigidity

#check @Unified.JointTransport.Rigidity.marked_solution_same_measure
#print axioms Unified.JointTransport.Rigidity.marked_solution_same_measure
#check @Unified.JointTransport.Rigidity.white_solution_same_values
#print axioms Unified.JointTransport.Rigidity.white_solution_same_values
#check @Unified.JointTransport.Rigidity.Pair.of_white
#print axioms Unified.JointTransport.Rigidity.Pair.of_white
#check @Unified.JointTransport.Rigidity.Pair.of_marked
#print axioms Unified.JointTransport.Rigidity.Pair.of_marked
