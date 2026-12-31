import L16R5.DF5Integrated

/-! The literal conditional sections need not be jointly measurable.
Every jointly measurable version gives the same spatial integral
on the physical time domain.  No premise is placed on the values of
the version before time 400 h. -/
open MeasureTheory Set Filter Unified SheTheorem ProbabilityTheory
open scoped Topology NNReal ENNReal
noncomputable section
namespace CriticalGeometry.DF5
open SHEClosed.Actual.Regularity
set_option maxHeartbeats 950000

universe w z r
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ} {X Y : Paths.Process Ω}
    {u v : Paths.Field Ω} {α γ k h s ρ σ : ℝ} {Φ : FiniteMeasure ℝ → ℝ}
    {E R : ℕ → ℝ → ℝ → Ω → ℝ}


theorem section_spatial (e : errorInput P F X Y u v k E) (n : ℕ) :
    spatialError P E n =ᵐ[volume.restrict (Ioi (400*scale n))]
      spatialError P (sectionError P F X Y u v k) n := by
  filter_upwards [(e n).2] with s es
  apply integral_congr_ae
  filter_upwards [es] with x ex
  exact congrArg (fun a => weight x * a)
    (integral_congr_ae (ex.mono fun w eq => congrArg (fun a => max a (0:ℝ)) eq))

theorem small_congr (eq : ∀ n,
    spatialError P E n =ᵐ[volume.restrict (Ioi (400*scale n))] spatialError P R n)
    (small : Small P E ρ) : Small P R ρ := by
  intro a b ha hab
  have he : ∀ᶠ n in atTop, spatialError P E n =ᵐ[volume.restrict (Icc a b)] spatialError P R n := by
    filter_upwards [scalesSmall ha] with n hn
    have sub : Icc a b ⊆ Ioi (400*scale n) :=
      fun _ hs => show 400*scale n < _ by linarith [hs.1,scalePos n]
    exact ae_restrict_of_ae_restrict_of_subset sub (eq n)
  obtain ⟨hi,ht⟩ := small a b ha hab
  constructor
  · filter_upwards [hi,he] with n i e
    exact i.congr_fun_ae e
  apply ht.congr'
  filter_upwards [he] with n e
  exact congrArg (fun t => t / scale n^ρ) (integral_congr_ae e)

theorem small_iff_section (e : errorInput P F X Y u v k E) :
    Small P E ρ ↔ Small P (sectionError P F X Y u v k) ρ :=
  ⟨small_congr (section_spatial e),small_congr (fun n => (section_spatial e n).symm)⟩

theorem section_integration (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v)
    (mf : Measurable Φ) (dom : ∀ ν, 0 ≤ Φ ν ∧ Φ ν ≤ wide 128 ν)
    (mx : Marginal P F X k ρ Φ) (my : Marginal P F Y k ρ Φ)
    (bound : localInput P F Φ X Y k ρ (sectionError P F X Y u v k)) :
    Small P (sectionError P F X Y u v k) ρ := by
  obtain ⟨E,e⟩ := error_sequence px py k
  exact (small_iff_section e).mp (integrated px py mf dom mx my e (change_version e bound))

theorem section_collapse (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α μ Y v)
    (mx : massInput P μ X) (my : massInput P μ Y)
    (vx : variationInput P μ X) (vy : variationInput P μ Y)
    (rate : 1 ≤ k+ρ) (small : Small P (sectionError P F X Y u v k) ρ) :
    ∀ᵐ w ∂P, ∀ t, X t w = Y t w := by
  obtain ⟨E,e⟩ := error_sequence px py k
  exact collapse px py mx my vx vy rate e ((small_iff_section e).mpr small)

end CriticalGeometry.DF5

#check @CriticalGeometry.DF5.section_spatial
#print axioms CriticalGeometry.DF5.section_spatial
#check @CriticalGeometry.DF5.small_congr
#print axioms CriticalGeometry.DF5.small_congr
#check @CriticalGeometry.DF5.small_iff_section
#print axioms CriticalGeometry.DF5.small_iff_section
#check @CriticalGeometry.DF5.section_integration
#print axioms CriticalGeometry.DF5.section_integration
#check @CriticalGeometry.DF5.section_collapse
#print axioms CriticalGeometry.DF5.section_collapse
