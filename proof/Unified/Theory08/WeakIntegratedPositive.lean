import Unified.Theory08.WeakIntegratedPositiveComparison
import DF5R9Physical

/-!
V8 integrated-error-proof, conditional on the same spectral witness
as the local lemma. No critical inequality is assumed. The spectral
universe and the space carrying the given pair may differ.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem CriticalGeometry
open scoped Topology NNReal ENNReal
namespace Unified.Theory08

set_option maxHeartbeats 950000
set_option maxRecDepth 3000

universe w z
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {Φ : FiniteMeasure ℝ → ℝ} {E : ℕ → ℝ → ℝ → Ω → ℝ}
    {α γ k ρ a b C ε K : ℝ} {n : ℕ}

open CriticalGeometry.DF5 CriticalGeometry.L40
open SHEUnified.Group12 (PaperWitness)
open Unified.Local17.Physical (Law powerIndex white_actual_law jump_actual_law)
open SHEClosed.Actual.Regularity
open SHEClosed.Joint (scaling)
variable {H : Law} {G : Measure ℝ → ℝ}

open Unified.JointTransport.Rigidity (Spectral levelExtensions)

/-- One constant for all pairs, selected from the single wide kernel.
The smaller term is a limit for each fixed pair and version. -/
theorem weak_integrated_positive_levels
    (e : Spectral H (powerIndex α γ) ρ Φ)
    (levels : levelExtensions Φ)
    (width : ∃ A : ℝ, unitWeight H (powerIndex α γ) ρ (256*402) (1/4) A) (hm : μ ≠ 0) (ha : 0 < a) (ab : a < b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : Type w} [ms : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
        {B : Filtration ℝ≥0 ms} [B.IsRightContinuous] [B.IsComplete Q]
        {A D : Paths.Process S} {f g : Paths.Field S},
      SharedZoomDriver Q B H α γ μ A D f g →
      WeightedStatement Q B A D f g (scaling α γ) ∧
      (∃ E, errorInput Q B A D f g (scaling α γ) E) ∧
      ∀ E, errorInput Q B A D f g (scaling α γ) E →
        PositiveWindow Q B Φ A D (scaling α γ) ρ a b C E := by
  have spec := eigen_width e width
  obtain ⟨C,hC,price⟩ := positive_window_price.{w} hm ha b spec
  refine ⟨C,hC,?_⟩
  intro S ms Q iq B rc cp A D f g pair
  rcases pair with ⟨W,hx,hy,rfl,eq⟩ | ⟨δ,N,hx,hy,rfl,eq⟩
  · have x := (gaussian_iff hm).mpr hx
    have y := (gaussian_iff hm).mpr hy
    have c : Coupled .white Q B γ μ μ A D f g := ⟨W,x,y⟩
    have localEst := white_local_levels.{w,w} hx.admissible (ρ:=ρ) (Φ:=Φ)
      (by rw [← eq]; exact e) levels
    have grid := uniform_grid (j:=.white) localEst c
    simp only [Driver.order] at grid
    have sg : NonnegativeDefect Q B Φ A D (scaling 2 γ) ρ := by
      intro h hh hu s hs t
      rw [localDefect_eq]
      exact localEst.1 c h hh hu s hs t
    refine ⟨weighted_white hm hx hy,error_sequence x.paths y.paths _,?_⟩
    intro E ei
    exact positive_window_of_sections x.paths y.paths
      (gaussianMassVariation hx).1 (gaussianMassVariation hy).1 spec.meas spec.dom sg
      grid (price S Q B A f (.inl ⟨W,hx,rfl,eq⟩))
      (price S Q B D g (.inl ⟨W,hy,rfl,eq⟩)) ha ab hC ei
  · have x := (stable_iff hm).mpr hx
    have y := (stable_iff hm).mpr hy
    have c : Coupled (.jump δ) Q B γ μ μ A D f g := ⟨N,x,y⟩
    have localEst := jump_local_levels.{w,w} δ hx.admissible (ρ:=ρ) (Φ:=Φ)
      (by rw [← eq]; exact e) levels
    have grid := uniform_grid (j:=.jump δ) localEst c
    simp only [Driver.order] at grid
    have sg : NonnegativeDefect Q B Φ A D (scaling δ.val γ) ρ := by
      intro h hh hu s hs t
      rw [localDefect_eq]
      exact localEst.1 c h hh hu s hs t
    refine ⟨weighted_jump hm hx hy,error_sequence x.paths y.paths _,?_⟩
    intro E ei
    exact positive_window_of_sections x.paths y.paths
      (stableMassVariation hx).1 (stableMassVariation hy).1 spec.meas spec.dom sg
      grid (price S Q B A f (.inr ⟨δ,N,hx,rfl,eq⟩))
      (price S Q B D g (.inr ⟨δ,N,hy,rfl,eq⟩)) ha ab hC ei

/-- Reuse the earlier all-version statement when the complete witness is available. -/
theorem weak_integrated_positive_error
    (q : PaperWitness.{z} α γ H ρ Φ G) (hm : μ ≠ 0) (ha : 0 < a) (ab : a < b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {S : Type w} [ms : MeasurableSpace S] {Q : Measure S} [IsProbabilityMeasure Q]
        {B : Filtration ℝ≥0 ms} [B.IsRightContinuous] [B.IsComplete Q]
        {A D : Paths.Process S} {f g : Paths.Field S},
      SharedZoomDriver Q B H α γ μ A D f g →
      WeightedStatement Q B A D f g (scaling α γ) ∧
      EveryVersion Q B A D f g (scaling α γ) ρ ∧
      ∀ E, errorInput Q B A D f g (scaling α γ) E →
        PositiveWindow Q B Φ A D (scaling α γ) ρ a b C E := by
  obtain ⟨e,width⟩ := Unified.QuantZoom.l16_inputs q
  obtain ⟨C,hC,price⟩ := weak_integrated_positive_levels.{w} e
    (rigid_levels_of_paper q) width hm ha ab
  refine ⟨C,hC,?_⟩
  intro S ms Q iq B rc cp A D f g pair
  obtain ⟨wt,_,win⟩ := price pair
  refine ⟨wt,?_,win⟩
  rcases pair with ⟨W,hx,hy,rfl,_⟩ | ⟨δ,N,hx,hy,rfl,_⟩
  · exact white_integrated_versions hx.admissible q hm hx hy
  · exact jump_integrated_versions δ hx.admissible q hm hx hy

/-- The statement with the integrals and the cutoff displayed.
Every admissible jointly measurable version has the same conclusion. -/
def IntegratedPositiveError (P : Measure Ω) [IsProbabilityMeasure P] (F : Filtration ℝ≥0 m)
    (X Y : Paths.Process Ω) (u v : Paths.Field Ω) (k ρ : ℝ) : Prop :=
  (∃ E, errorInput P F X Y u v k E) ∧
  ∀ E, errorInput P F X Y u v k E → ∀ a b : ℝ, 0 < a → a < b →
    (∀ n, 400*scale n < a → IntegrableOn (spatialError P E n) (Icc a b)) ∧
    (∀ᶠ n in atTop, IntegrableOn (spatialError P E n) (Icc a b)) ∧
    Tendsto (fun n => (∫ s in Icc a b, spatialError P E n s) / scale n^ρ)
      atTop (𝓝 0) ∧
    (fun n => ∫ s in Icc a b, ∫ x, CriticalGeometry.weight x * ∫ ω, max (E n s x ω) 0 ∂P)
      =o[atTop] (fun n => scale n^ρ) ∧
    UniformIntegrable (normalizedField E ρ a) 1 (windowMeasure P a b)

variable [F.IsRightContinuous] [F.IsComplete P]

/-- Only the eigenfunction bounds, level extensions and the single
wide weight at (256·402, 1/4, 8) are needed. -/
theorem shared_integrated_positive_levels (e : Spectral H (powerIndex α γ) ρ Φ)
    (levels : levelExtensions Φ)
    (width : ∃ A : ℝ, unitWeight H (powerIndex α γ) ρ (256*402) (1/4) A)
    (hm : μ ≠ 0) (pair : SharedZoomDriver P F H α γ μ X Y u v) :
    IntegratedPositiveError P F X Y u v (scaling α γ) ρ := by
  obtain ⟨_,_,p⟩ := weak_integrated_positive_levels.{w} e levels width hm zero_lt_one
    (by norm_num : (1:ℝ) < 2)
  refine ⟨(p pair).2.1,?_⟩
  intro E ei a b ha ab
  obtain ⟨_,_,r⟩ := weak_integrated_positive_levels.{w} e levels width hm ha ab
  have win := (r pair).2.2 E ei
  have ev : ∀ᶠ n in atTop, IntegrableOn (spatialError P E n) (Icc a b) := by
    filter_upwards [scalesSmall ha] with n hn
    exact win.outer n (by linarith [scalePos n])
  exact ⟨win.outer,ev,win.ratio,win.little,win.uniform⟩

theorem white_integrated_positive_levels {W : WhiteNoise P F}
    (hg : 1/2 ≤ γ ∧ γ < 1)
    (e : Spectral (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) ρ Φ)
    (levels : levelExtensions Φ)
    (width : ∃ A : ℝ, unitWeight (Shift.whiteKernel.{z} hg) (powerIndex 2 γ) ρ (256*402) (1/4) A)
    (hm : μ ≠ 0) (sx : Gaussian.WeakSolution W γ μ X u) (sy : Gaussian.WeakSolution W γ μ Y v) :
    IntegratedPositiveError P F X Y u v (scaling 2 γ) ρ :=
  shared_integrated_positive_levels e levels width hm
    (.inl ⟨W,sx,sy,rfl,Theory15.white_universe.{z,w} hg⟩)

theorem jump_integrated_positive_levels {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    (hg : 1/δ.val ≤ γ ∧ γ < 1)
    (e : Spectral (Shift.jumpKernel.{z} (b:=δ) hg) (powerIndex δ.val γ) ρ Φ)
    (levels : levelExtensions Φ)
    (width : ∃ A : ℝ, unitWeight (Shift.jumpKernel.{z} (b:=δ) hg)
      (powerIndex δ.val γ) ρ (256*402) (1/4) A)
    (hm : μ ≠ 0) (sx : Stable.LocalWeakSolution N γ μ X u) (sy : Stable.LocalWeakSolution N γ μ Y v) :
    IntegratedPositiveError P F X Y u v (scaling δ.val γ) ρ :=
  shared_integrated_positive_levels e levels width hm
    (.inr ⟨δ,N,sx,sy,rfl,Theory15.jump_universe.{z,w} (b:=δ) hg⟩)

theorem shared_integrated_positive_error (q : PaperWitness.{z} α γ H ρ Φ G)
    (hm : μ ≠ 0) (pair : SharedZoomDriver P F H α γ μ X Y u v) :
    IntegratedPositiveError P F X Y u v (scaling α γ) ρ := by
  obtain ⟨_,_,p⟩ := weak_integrated_positive_error.{w,z} q hm zero_lt_one
    (by norm_num : (1:ℝ) < 2)
  refine ⟨(p pair).2.1.1,?_⟩
  intro E ei a b ha ab
  obtain ⟨_,_,r⟩ := weak_integrated_positive_error.{w,z} q hm ha ab
  obtain ⟨_,every,win⟩ := r pair
  have u := win E ei
  obtain ⟨ev,lim⟩ := every.2 E ei a b ha ab
  exact ⟨u.outer,ev,lim,u.little,u.uniform⟩

theorem white_weak_integrated_positive_error {W : WhiteNoise P F}
    (q : PaperWitness.{z} 2 γ H ρ Φ G) (hm : μ ≠ 0)
    (sx : Gaussian.WeakSolution W γ μ X u) (sy : Gaussian.WeakSolution W γ μ Y v) :
    IntegratedPositiveError P F X Y u v (scaling 2 γ) ρ := by
  have eq := (q.2.1 _ (white_actual_law.{z} sx.admissible)).symm.trans
    (Theory15.white_universe.{z,w} sx.admissible)
  exact shared_integrated_positive_error q hm (.inl ⟨W,sx,sy,rfl,eq⟩)

theorem jump_weak_integrated_positive_error {δ : Stable.Index} {N : Stable.MarkedPRM δ P F}
    (q : PaperWitness.{z} δ.val γ H ρ Φ G) (hm : μ ≠ 0)
    (sx : Stable.LocalWeakSolution N γ μ X u) (sy : Stable.LocalWeakSolution N γ μ Y v) :
    IntegratedPositiveError P F X Y u v (scaling δ.val γ) ρ := by
  have eq := (q.2.1 _ (jump_actual_law.{z} (a:=δ) sx.admissible)).symm.trans
    (Theory15.jump_universe.{z,w} (b:=δ) sx.admissible)
  exact shared_integrated_positive_error q hm (.inr ⟨δ,N,sx,sy,rfl,eq⟩)

end Unified.Theory08
