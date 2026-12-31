import Unified.Theory15.WeakPastDetectionTrim

/-! From a coupling criterion restricted to compactly supported starts
to the test formulation on every Y-sublevel. In particular the two
untruncated starts can have arbitrarily large total mass. -/
open MeasureTheory Filter Set SheTheorem
open ProbabilityTheory hiding moment moment_zero
open scoped NNReal ENNReal Topology ContDiff
noncomputable section
namespace Unified.Local17.Physical
universe v
variable {i : Option Stable.Index} {γ k b : ℝ} {K : Law}

def boundaryCompactTransport (K : Law) (k b : ℝ) : Prop :=
  ∀ L : ℝ, 0 < L → ∀ R : ℝ, 0 < R → ∀ d : ℝ, 0 < d →
    ∃ (m : ℕ) (g : Fin m → SmoothTest) (δ : ℝ), 0 < δ ∧
      ∀ μ : FM, moment μ 128 ≤ L → (μ : Measure ℝ) {x : ℝ | R < |x|} = 0 →
      ∀ ν : FM, moment ν 128 ≤ L → (ν : Measure ℝ) {x : ℝ | R < |x|} = 0 →
        (∀ j, |(∫ x, (g j).val x ∂(μ : Measure ℝ)) -
          ∫ x, (g j).val x ∂(ν : Measure ℝ)| < δ) →
        boundaryTransport K k b d μ ν

theorem boundary_order_joint (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioc (0:ℝ) 1) {μ ν : FM}
    (le : (ν : Measure ℝ) ≤ (μ : Measure ℝ)) :
    ∃ p, orderedFullLaw (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b μ ν p := by
  rw [← Theory09.ordered_kernel_universe.{v} hg]
  exact ordered_weak_kernel hg (Theory09.ordered_power_weak_family hg) hb le

set_option maxHeartbeats 2500000 in
theorem boundary_test_smoothing (hb : b ∈ Ioo (0:ℝ) 1)
    (heat : ∀ μ, heatRead K b μ)
    (order : ∀ μ ν : FM, (ν : Measure ℝ) ≤ (μ : Measure ℝ) →
      ∃ p, orderedFullLaw K k b μ ν p)
    (localLaw : boundaryCompactTransport K k b) :
    testSmoothing (transition K k b) (1/8) := by
  intro f A mf norm L hl ε ep
  obtain ⟨d,hd,tol⟩ := boundary_transport_tolerance b k L A
    (by positivity : 0 < ε/3)
  obtain ⟨R,hR,small⟩ := boundary_trim_input hb k hl hd
  obtain ⟨m,g,δ,pδ,near⟩ := localLaw L hl (2*R) (by positivity) d hd
  let χ := boundaryCut R hR
  let t : Fin m → ℝ → ℝ := fun j x => χ x * (g j).val x
  refine ⟨m,t,δ,pδ,fun j => χ.contDiff.mul (g j).property.1,
    fun j => χ.hasCompactSupport.mul_right,?_⟩
  intro μ hu ν hv close n
  let G := act (full K k b) (restoreZero 0 (f n))
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have cmp (x y : FM) (hx : moment x 128 ≤ L) (hy : moment y 128 ≤ L)
      (w : boundaryTransport K k b d x y) : |G x - G y| ≤ ε/3 :=
    (boundary_transport_bound bi heat hl hx hy hd w (mf n) (norm n)).trans tol
  have side (x : FM) (hx : moment x 128 ≤ L) : |G x - G (boundaryTrim hR x)| ≤ ε/3 := by
    have le : (boundaryTrim hR x : Measure ℝ) ≤ (x : Measure ℝ) :=
      boundary_cut_measure_le hR x
    obtain ⟨p,joint⟩ := order x _ le
    exact cmp _ _ hx ((boundary_trim_level hR x).trans hx)
      (boundary_transport_of_order bi heat joint le (small x hx))
  have hμ : moment (boundaryTrim hR μ.val) 128 ≤ L := (boundary_trim_level hR _).trans hu
  have hν : moment (boundaryTrim hR ν.val) 128 ≤ L := (boundary_trim_level hR _).trans hv
  have mid : |G (boundaryTrim hR μ.val) - G (boundaryTrim hR ν.val)| ≤ ε/3 := by
    refine cmp _ _ hμ hν (near _ hμ (boundary_trim_inside hR _) _ hν
      (boundary_trim_inside hR _) ?_)
    intro j
    rw [boundary_trim_test,boundary_trim_test]
    exact close j
  have eq (x : State) : G x.val = act (transition K k b) (f n) x := by
    unfold G
    rw [full_restored hb.1 (heat 0) (mf n) k,restoreZero_val]
  rw [← eq μ,← eq ν]
  have e1 := side μ.val hu
  have e2 := side ν.val hv
  rw [abs_sub_comm] at e2
  exact (abs_sub_le (G μ.val) (G (boundaryTrim hR μ.val)) (G ν.val)).trans
    ((add_le_add e1 ((abs_sub_le _ (G (boundaryTrim hR ν.val)) _).trans
      (add_le_add mid e2))).trans_eq (by ring))

theorem boundary_ordered_test_smoothing (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1)
    (hb : b ∈ Ioo (0:ℝ) 1)
    (localLaw : boundaryCompactTransport (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b) :
    testSmoothing (transition (orderedKernel.{v} i hg) (powerIndex (orderedAlpha i) γ) b) (1/8) := by
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have actual := ordered_actual.{v} hg
  exact boundary_test_smoothing hb (fun μ => ((actual_states actual).1 μ).heat b bi)
    (fun _ _ le => boundary_order_joint hg bi le) localLaw

end Unified.Local17.Physical
end

#check @Unified.Local17.Physical.boundary_order_joint
#print axioms Unified.Local17.Physical.boundary_order_joint
#check @Unified.Local17.Physical.boundary_test_smoothing
#print axioms Unified.Local17.Physical.boundary_test_smoothing
#check @Unified.Local17.Physical.boundary_ordered_test_smoothing
#print axioms Unified.Local17.Physical.boundary_ordered_test_smoothing
