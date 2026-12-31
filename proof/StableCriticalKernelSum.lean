import G19Critical
import Mathlib.Probability.Independence.Basic

/-! Retain the independent two-copy realization in the already proved
stable critical construction. The ordered family alone forgets this
independence, so project the actual product construction before applying
the canonical ordered-kernel marginal identities. -/
open Filter Set MeasureTheory ProbabilityTheory Unified Unified.Mild
open SHEClosed.Joint SHEClosed.Conditional SHEClosed.Actual
open SHEClosed.Actual.Tight SHEClosed.Actual.PathSpace SHEClosed.Actual.Inclusion
open SheTheorem Unified.Stable
open Unified.Local17.Physical
open scoped NNReal ENNReal Topology BoundedContinuousFunction
noncomputable section
namespace SHEUnified.Group19.Triangle

local notation "FM" => FiniteMeasure ℝ
set_option maxHeartbeats 1000000

theorem critical_sum_meas : Measurable (fun p : FM × FM => p.1+p.2) := by
  have msum : Measurable (fun p : FM × FM => (p.1+p.2).toMeasure) := by
    apply Measure.measurable_of_measurable_coe
    intro A hA
    have one : Measurable (fun p : FM × FM => p.1.toMeasure) := measurable_fst.subtypeVal
    have two : Measurable (fun p : FM × FM => p.2.toMeasure) := measurable_snd.subtypeVal
    exact ((Measure.measurable_coe hA).comp one).add ((Measure.measurable_coe hA).comp two)
  exact msum.subtype_mk

/-- The true critical stable branching law, retaining both independent
copies through the actual driver rescaling of L26. This is the original
state-only kernel, not a separately chosen law or a product assumption. -/
theorem stable_critical_kernel_sum (a : Stable.Index)
    (hg : 1 / orderedAlpha (some a) ≤ 1/a.val ∧ 1/a.val < 1)
    (t : ℝ≥0) {μ δ : FM} (hm : μ≠0) (hd : δ≠0) :
    (((orderedKernel.{0} (some a) hg t μ).prod (orderedKernel.{0} (some a) hg t δ)).map
      (fun p : FM×FM => p.1+p.2)) = orderedKernel.{0} (some a) hg t (μ+δ) := by
  have h : 1/a.val < 1 := (div_lt_one (zero_lt_one.trans a.property.1)).mpr a.property.1
  obtain ⟨Λ,l,R,hR,H,hc,hr,D,X,v,hx,_⟩ := Series.stable_ordered_power
    (fun i : Bool => if i then δ else μ) a le_rfl h
  obtain ⟨D',B,e,g,_,_,p⟩ := marked_copy D
  have hu : LocalWeakSolution D (1/a.val) μ (X false) (v false) := (hx false).1
  have hz : LocalWeakSolution D (1/a.val) δ (X true) (v true) := (hx true).1
  have firstU := retained_marked (first_retains R H) e hu
  have secondZ := retained_marked (second_retains R H) g hz
  obtain ⟨A,_,out⟩ := stable_critical_pair p firstU secondZ
  have hU₀ : orderedWeak (some a) (1/a.val) R H μ (X false) := ⟨D,v false,hu⟩
  have hZ₀ : orderedWeak (some a) (1/a.val) R H δ (X true) := ⟨D,v true,hz⟩
  have hU := ordered_weak_law hg hm hU₀ t
  have hZ := ordered_weak_law hg hd hZ₀ t
  have hn : μ+δ≠0 := by
    intro he
    apply hm
    apply Subtype.ext
    have hle : μ.toMeasure ≤ (μ+δ).toMeasure := fun _ => le_self_add
    rw [he] at hle
    exact le_antisymm hle (fun _ => bot_le)
  have hOut : orderedWeak (some a) (1/a.val) (twice R) (productF R H) (μ+δ)
      (process (first R) (X false)+process (second R) (X true)) :=
    ⟨A,Inclusion.field (first R) (v false)+Inclusion.field (second R) (v true),out.upper⟩
  have hsum := ordered_weak_law hg hn hOut t
  let f : Twice R→FM := X false t ∘ first R
  let g₀ : Twice R→FM := X true t ∘ second R
  have mf : Measurable f := hU.1.comp (first_law R).measurable
  have mg : Measurable g₀ := hZ.1.comp (second_law R).measurable
  have hind : IndepFun f g₀ (twice R) := two_independent R hU.1 hZ.1
  have hp := hind.map_prod_eq_prod_map_map mf.aemeasurable mg.aemeasurable
  have lf : (twice R).map f = orderedKernel.{0} (some a) hg t μ := by
    change (twice R).map (X false t ∘ first R) = _
    rw [← Measure.map_map hU.1 (first_law R).measurable,(first_law R).map_eq,hU.2]
  have lg : (twice R).map g₀ = orderedKernel.{0} (some a) hg t δ := by
    change (twice R).map (X true t ∘ second R) = _
    rw [← Measure.map_map hZ.1 (second_law R).measurable,(second_law R).map_eq,hZ.2]
  rw [← lf,← lg,← hp,Measure.map_map critical_sum_meas (mf.prodMk mg)]
  exact hsum.2

end SHEUnified.Group19.Triangle
#print axioms SHEUnified.Group19.Triangle.critical_sum_meas
#print axioms SHEUnified.Group19.Triangle.stable_critical_kernel_sum

