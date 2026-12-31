import Unified.L15Boundary.CanonicalTicket
import Unified.L15Boundary.CanonicalCluster
import Unified.Local16.StrongV8Actual
import Unified.Local16.StrongAmbientActual
import Unified.Local16.StrongSamplesActual

/-! Choose the coefficient and realize the actual solution for the
pre-edit grid. Both the gate scale and the detection scale are met by
the very same regularization. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology Unified SheTheorem
open scoped NNReal ENNReal ProbabilityTheory
open SHEUnified.PairFive.Repair SHEUnified.PairFive.Restart
open SHEUnified.PairFive (labels finite_labels distance)
open Unified.Local16 Unified.Local16.Strong Unified.Theory07.Killing
open DS5.Grid DS5.Ordered
open G23.JointLaw (Space)
open DotCM.Canon
namespace SHEUnified.PairFive.Separate.Canonical
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
  Space.m Space.prob Space.complete Space.rc
universe w
set_option maxHeartbeats 3000000
set_option synthInstance.maxSize 540
variable {k β L b c C h q H K A d p₀ ξ R γ : ℝ}
  {N J : ℕ} {hh : 0 < h} {hq : 2 < q} {hk : 0 < K} {hA : 0 < A}
  {μ : State}

def pointLaw : Measure Unit := Measure.dirac ()

instance point_prob : IsProbabilityMeasure pointLaw := by unfold pointLaw; infer_instance

theorem white_setup (ok : RootAux.Admissible 2 γ)
    (weights : UniformWeights.{0} 2 γ β L b c C μ)
    (hb : 0 < b) (hN : 1 ≤ N) (hξ : 0 < ξ) (R : ℝ)
    {ξ₀ : ℝ} (h₀ : 0 < ξ₀) :
    let h := b^N
    ∃ (V : Space.{0}) (W : WhiteNoise V.P V.ℱ) (reg : Fixed 2)
      (X : Paths.Process (Sample W pointLaw)) (x : Paths.Field (Sample W pointLaw)),
        Room reg ξ R ∧ Room reg (ξ₀*h^(power 2 γ)) 1 ∧
        SchemePath (.white (driver W pointLaw)) reg.scheme γ μ X x ∧
        Nonempty (Weights (law W pointLaw) (history W pointLaw) X
          (power 2 γ) β L b c C h N (pow_pos hb N)) := by
  intro h
  obtain ⟨ξ₁,R₁,h₁,use⟩ := weights N hN
  let a := min ξ (min ξ₁ (ξ₀ * h^(power 2 γ)))
  have hp : 0 < h := pow_pos hb N
  have ha : 0 < a := lt_min hξ (lt_min h₁ (mul_pos h₀ (Real.rpow_pos_of_pos hp _)))
  let reg : Fixed 2 := ⟨a,ha,univ,ordConnected_univ,
    fun l => False.elim (lt_irrefl _ l),fun _ => rfl⟩
  obtain ⟨V,_,W,_,_,_,_⟩ := white_common (fun _ : Unit => μ) reg ok
  obtain ⟨ρ,ip,U,im,f,rep,_,_⟩ := strong_regularization_white.{0} reg ok
  have sol := realize_white (driver W pointLaw) μ (b:=reg) ok rep
  refine ⟨V,W,reg,_,_,⟨min_le_left ..,fun _ => subset_univ _⟩,
    ⟨(min_le_right ..).trans (min_le_right ..),fun _ => subset_univ _⟩,sol,?_⟩
  exact use (Z:=.white (driver W pointLaw)) (reg:=reg)
    ((min_le_right ..).trans (min_le_left ..)) (subset_univ _) sol hp

theorem marked_setup (j : Stable.Index) (ok : RootAux.Admissible j.val γ)
    (weights : UniformWeights.{0} j.val γ β L b c C μ)
    (hb : 0 < b) (hN : 1 ≤ N) (hξ : 0 < ξ) (R : ℝ)
    {ξ₀ : ℝ} (h₀ : 0 < ξ₀) (R₀ : ℝ) :
    let h := b^N
    ∃ (V : Space.{0}) (D : Stable.MarkedPRM j V.P V.ℱ) (reg : Fixed j.val)
      (X : Paths.Process V.Ω) (x : Paths.Field V.Ω),
        Room reg ξ R ∧ Room reg (ξ₀*h^(power j.val γ)) R₀ ∧
        SchemePath (.marked D) reg.scheme γ μ X x ∧
        Nonempty (Weights V.P V.ℱ X (power j.val γ) β L b c C h N (pow_pos hb N)) := by
  intro h
  obtain ⟨ξ₁,R₁,h₁,use⟩ := weights N hN
  let a := min ξ (min ξ₁ (ξ₀ * h^(power j.val γ)))
  let r := max (R+1) (max (R₀+1) R₁)
  have hp : 0 < h := pow_pos hb N
  have ha : 0 < a := lt_min hξ (lt_min h₁ (mul_pos h₀ (Real.rpow_pos_of_pos hp _)))
  let reg : Fixed j.val := ⟨a,ha,Icc (-r) r,ordConnected_Icc,
    fun _ => isCompact_Icc.isBounded,fun eq => False.elim (j.property.2.ne eq)⟩
  have cover (v : ℝ) (hv : v ≤ r) : Icc (-v) v ⊆ reg.A := Icc_subset_Icc (neg_le_neg hv) hv
  obtain ⟨V,_,D,X,x,sol,_⟩ := marked_common (fun _ : Unit => μ) j reg ok
  refine ⟨V,D,reg,X (),x (),⟨min_le_left ..,fun _ => cover _ (le_max_left ..)⟩,
    ⟨(min_le_right ..).trans (min_le_right ..),
      fun _ => cover _ ((le_max_left ..).trans (le_max_right ..))⟩,sol (),?_⟩
  exact use (Z:=.marked D) (reg:=reg) ((min_le_right ..).trans (min_le_left ..))
    (cover _ ((le_max_right ..).trans (le_max_right ..))) (sol ()) hp

end SHEUnified.PairFive.Separate.Canonical

