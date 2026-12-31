import R10Geometry
/- Geometry declarations projected from the L09 R24 archive and DS5R16Cell.
   Namespaced separately to avoid the old production umbrella import. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open Unified.Local16 Unified.Local16.Strong
open Unified.Local17.Zoom
open Unified.Local17.Physical (powerIndex focus)
open SHEUnified.Group22.PathReader (leftDensity)
open Unified.Stable
open SHEClosed.Actual.Tight.Series (MarkedPath)
open scoped NNReal ENNReal Unified.Conv Topology
namespace DotCM.Fields.R24
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable cad_standard
set_option maxHeartbeats 3300000
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] [F.IsRightContinuous] {γ ξ h : ℝ} {r : ℝ≥0} {i : Stable.Index}
    {u : Paths.Field Ω} {X : Paths.Process Ω} {μ : State}
open DS5
open DS5.Moments (markBox spaceBox timeBox amp amp_eq amp_bounds)
open DS5.First (loc site old present τ)
open scoped Classical
open DS5.Config (Sample probLaw driver)
variable {t : ℝ≥0} {x : ℝ}


omit m in
theorem scaled_at (s : ℝ≥0) (hr : 0 < r) (k x : ℝ)
    (v : Paths.Field Ω) (z : Ω) (i : Stable.Index) (p : Point) :
    (scaledU s r k x v p.1 z p.2.1 : ℝ) =
      (r:ℝ)^(-k)*(v (restorePoint s r x i p).1 z (restorePoint s r x i p).2.1 : ℝ) := by
  simp only [scaledU,Local17.Zoom.field,NNReal.coe_mul,
    Real.coe_toNNReal _ (by positivity : 0 ≤ (r:ℝ)^(-k)),mul_add,mul_div_cancel₀ s hr.ne',restorePoint]

theorem local_mass (D : MarkedPRM i P F) (ht : h.toNNReal ≤ t) (hh : 0 < h)
    (x : ℝ) {ε : ℝ} (he : 0 < ε) (V : Ω → ℝ) (k ξ γ : ℝ) (Y : Paths.Process Ω) :
    let s := t-h.toNNReal
    let J := normalizedMarks D s (Real.toNNReal_pos.mpr hh) x
    let u := scaledU s h.toNNReal k x (leftDensity Y)
    ∀ᵐ z ∂P, sourceSize D s (Real.toNNReal_pos.mpr hh) x he V k ξ γ Y z =
      if 0 < V z then DS5.Box.actualMass J ε ξ γ u z else 0 := by
  intro s J u
  let W := cell i t x ε h hh
  let M := markBox i ε
  let d := Jump.markUnit i h.toNNReal
  let p := site J M
  have hr := Real.toNNReal_pos.mpr hh
  have hd : 0 < d := unit_pos i hr
  have hc : 1 < 1+ε := by linarith
  have eW : (Gate.actualBand i s hr x hc).carrier = W.carrier :=
    (interval_eq i ht hh x he).symm
  have ep : present J M = present D W := physical_present D ht hh x ε
  filter_upwards [physical_site D ht hh x ε] with z ez
  have hval : sourceSize D s hr x he V k ξ γ Y z =
      if 0 < V z ∧ z ∈ present D W ∧ Marks.cdf i ε ((site D W z).2.2/d) < 1/2 then
        Gate.active ξ γ ((h.toNNReal:ℝ)^(-k)*(leftDensity Y (site D W z).1 z
          (site D W z).2.1 : ℝ)) *
          (Marks.raiseMark i ε ((site D W z).2.2/d) - (site D W z).2.2/d)
      else 0 := by
    dsimp only [sourceSize]
    erw [eW]
    split <;> split <;> first | rfl | contradiction
  rw [hval,DS5.Box.mass_formula]
  by_cases hv : 0 < V z
  · by_cases hw : z ∈ present D W
    · have e : site D W z = restorePoint s h.toNNReal x i (p z) := ez hw
      have e₁ : (site D W z).2.2/d = (p z).2.2 := by
        rw [e]; exact mul_div_cancel_left₀ _ hd.ne'
      have e₂ : ((h.toNNReal:ℝ)^(-k)*(leftDensity Y (site D W z).1 z
          (site D W z).2.1 : ℝ)) = (u (p z).1 z (p z).2.1 : ℝ) := by
        rw [e]
        exact (scaled_at s hr k x (leftDensity Y) z i (p z)).symm
      rw [e₁,e₂]
      simp only [hv,hw,true_and,ite_true,Moments.firstSource,
        show z ∈ present J (markBox i ε) from ep.symm ▸ hw,true_and,
        Moments.amp,max_eq_left (NNReal.coe_nonneg _),Gate.active]
      rfl
    have hm : z ∉ present J (markBox i ε) := ep.symm ▸ hw
    simp [hw,Moments.firstSource,hm]
  simp [hv]

end DotCM.Fields.R24
#check @DotCM.Fields.R24.scaled_at
#print axioms DotCM.Fields.R24.scaled_at
#check @DotCM.Fields.R24.local_mass
#print axioms DotCM.Fields.R24.local_mass
