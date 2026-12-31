import Unified.Theory11.OuterCover
import Unified.Theory14.StrictEndpoint

/-! Isolated application to StrictVisits at f7d349e02. The hitting inputs
are retained explicitly and only the geometry is discharged here. -/
noncomputable section
open MeasureTheory Filter Set Topology Unified.Theory14.StrictVisits
open scoped ENNReal
namespace Unified.Theory11.SpectralCover

variable {b r D : ℝ}

theorem outer_mesh14 (hb : b ∈ Ioo (0:ℝ) 1) :
    Tendsto (fun n => mesh (outerWindow b n)) atTop (𝓝 0) :=
  (outer_two_cover hb).2.2.2.2

theorem outer_cells14 {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Γ : Ω → Set ℝ} {H : Set Ω}
    (hb : b ∈ Ioo (0:ℝ) 1) (hr : r ∈ Icc (Real.sqrt b) 1)
    (hp : 0 < P H)
    (hi : ∀ᵐ ω ∂P, ω ∈ H → (Γ ω ∩ Ioo (-2) 2).Infinite)
    (hm : ∀ n j, MeasurableSet (cellHit Γ (outerWindow b n j)))
    (hd : 0 ≤ D)
    (one : ∀ n j, P.real (cellHit Γ (outerWindow b n j)) ≤ D * r ^ n) :
    Real.sqrt b < r := by
  obtain ⟨_,windows,covers,_,_⟩ := outer_two_cover hb
  exact strict_radius_of_cells (ι := OuterIndex b) (I := outerWindow b)
    hb hr hp hi (outerCenter b) windows covers hm (outer_size hb) hd one

end Unified.Theory11.SpectralCover

#check Unified.Theory11.SpectralCover.outer_mesh14
#print axioms Unified.Theory11.SpectralCover.outer_mesh14
#check Unified.Theory11.SpectralCover.outer_cells14
#print axioms Unified.Theory11.SpectralCover.outer_cells14
#check Unified.Theory14.StrictVisits.strict_radius_of_cells
#print axioms Unified.Theory14.StrictVisits.strict_radius_of_cells
