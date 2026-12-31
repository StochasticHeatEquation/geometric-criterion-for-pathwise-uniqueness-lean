import DotL11LocalMoment
import Actual.FullSolution
import RigidClosure.TestControl
import Unified.DotTakeover.QuantZoom.L16

open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped NNReal ENNReal Topology
noncomputable section
namespace CriticalGeometry.DF5.Original
open Unified.Local17 Unified.JointTransport
open SHEUnified.Group12 (PaperWitness)
open SHEClosed.Actual.Regularity
set_option maxRecDepth 2000
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 160000
universe w z
variable {K : Physical.Law} {α γ ρ k h s x ε C : ℝ}
    {Φ : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}
    {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {μ ν : FiniteMeasure ℝ}
    {X Y : Paths.Process Ω} {u v : Paths.Field Ω}

open Unified.QuantZoom

/-- Only deterministic positive times are used. This does not interchange the
    universal time quantifier with the almost-everywhere quantifier. -/
theorem zero_at (ix : massInput P μ X) (hμ : μ = 0) (hs : 0 < s) :
    ∀ᵐ ω ∂P, X s.toNNReal ω = 0 := by
  subst μ
  obtain ⟨hi,hu⟩ := ix s hs
  have hn : 0 ≤ (fun ω => (X s.toNNReal ω : Measure ℝ).real univ) :=
    fun _ => measureReal_nonneg
  have hm := (integral_eq_zero_iff_of_nonneg hn hi).mp
    (le_antisymm (by simpa using hu) (integral_nonneg hn))
  filter_upwards [hm] with ω hw
  apply Subtype.ext
  change (X s.toNNReal ω : Measure ℝ) = 0
  exact Measure.measure_univ_eq_zero.mp ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp hw)

theorem zoom_zero (d k x : ℝ) : zoomState 0 d k x = 0 := by
  apply Subtype.ext
  change CriticalGeometry.zoomLaw (0 : Measure ℝ) d k x = 0
  simp [CriticalGeometry.zoomLaw]

theorem pair_zero (ix : massInput P μ X) (iy : massInput P ν Y)
    (hz : μ = 0 ∨ ν = 0) (hs : 0 < s) (d k x : ℝ) :
    ∀ᵐ ω ∂P, zoomState (X s.toNNReal ω) d k x = 0 ∨
      zoomState (Y s.toNNReal ω) d k x = 0 := by
  rcases hz with hμ | hν
  · filter_upwards [zero_at ix hμ hs] with ω hw
    exact Or.inl (by rw [hw,zoom_zero])
  · filter_upwards [zero_at iy hν hs] with ω hw
    exact Or.inr (by rw [hw,zoom_zero])

theorem zero_deficit (ix : massInput P μ X) (iy : massInput P ν Y)
    (hz : μ = 0 ∨ ν = 0) (hΦ : Φ 0 = 0) (hh : 0 < h) (hs : 400*h < s)
    (F : Filtration ℝ≥0 m) (k ρ x : ℝ) :
    ∀ᵐ ω ∂P, Dh P F Φ X Y k ρ h s x ω = 0 := by
  have i := pair_zero ix iy hz (sub_pos.mpr hs) (402*h) k x
  have f := pair_zero ix iy hz (show 0 < s+h by linarith) h k x
  have z : (fun ω => Real.sqrt (Φ (terminalZoom X k s h x h ω) * Φ (terminalZoom Y k s h x h ω))) =ᵐ[P]
      (0 : Ω → ℝ) := by
    filter_upwards [f] with ω hw
    rw [final_zoom,final_zoom]
    rcases hw with hx | hy
    · simp [hx,hΦ]
    · simp [hy,hΦ]
  have ce := condExp_congr_ae (m := F (cut s h)) z
  rw [condExp_zero] at ce
  filter_upwards [i,ce] with ω hi hc
  unfold Dh
  rw [hc,initial_zoom,initial_zoom]
  unfold cut
  rcases hi with hx | hy
  · simp [hx,hΦ]
  · simp [hy,hΦ]

theorem mixed_zero : mixedMoment 0 = 0 := by
  have e : heatMoment 0 1 = 0 := by simp [heatMoment]
  rw [mixedMoment,e,Real.zero_rpow (by norm_num : (1/2048:ℝ) ≠ 0),zero_mul]

/-- Either vanishing initial state gives both terms on the left equal to zero.
    There is no dependence of the constant on which initial state vanishes. -/
theorem zero_sections (px : Paths.PathData P F α μ X u)
    (py : Paths.PathData P F α ν Y v)
    (mx : firstMomentInput P F X u) (my : firstMomentInput P F Y v)
    (ix : massInput P μ X) (iy : massInput P ν Y)
    (hz : μ = 0 ∨ ν = 0) (hΦ : Φ 0 = 0) (he : 0 < ε) (k ρ C : ℝ) :
    Sections P F Φ X Y u v k ρ ε C := by
  intro h hh hu s hs x
  have i := pair_zero ix iy hz (sub_pos.mpr hs) h k x
  have e := two_bounds (k := k) (x := x) px py mx my hh hu hs ix iy
  filter_upwards [i,e,zero_deficit ix iy hz hΦ hh hs F k ρ x] with ω hi hw hd
  rw [hd,signed_error,mul_zero,add_zero]
  refine ⟨le_rfl,le_trans (b := (0:ℝ)) ?_ ?_⟩
  · change startState X k h s x ω = 0 ∨ startState Y k h s x ω = 0 at hi
    rcases hi with hx | hy
    · simpa only [hx,mixed_zero,mul_zero] using hw.1
    · simpa only [hy,mixed_zero,mul_zero] using hw.2
  · exact mul_nonneg he.le (add_nonneg (wideNonneg (ξ X k h s x ω) (256*402))
      (wideNonneg (ξ Y k h s x ω) (256*402)))

theorem weak_local_error_white (hg : 1/2 ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} 2 γ K ρ Φ G) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (W : WhiteNoise P F), Gaussian.WeakSolution W γ μ X u → Gaussian.WeakSolution W γ ν Y v →
      Sections P F Φ X Y u v (SHEClosed.Joint.scaling 2 γ) ρ ε C := by
  obtain ⟨B,hB,est⟩ := local_error_white.{w,z} hg q he
  refine ⟨B,hB,?_⟩
  intro S mS Q ip L r c μ ν X Y u v W hx hy
  by_cases hz : μ = 0 ∨ ν = 0
  · exact zero_sections (gaussian_paths hx) (gaussian_paths hy)
      (gaussianFirst hx) (gaussianFirst hy) (gaussianMassVariation hx).1
      (gaussianMassVariation hy).1 hz (l16_white q hg).1.at_zero he _ _ _
  · exact est W ((gaussian_iff (fun a => hz (Or.inl a))).mpr hx)
      ((gaussian_iff (fun a => hz (Or.inr a))).mpr hy)

theorem weak_local_error_jump (a : Stable.Index) (hg : 1/a.val ≤ γ ∧ γ < 1)
    (q : PaperWitness.{z} a.val γ K ρ Φ G) (he : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω}
      [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
      {μ ν : FiniteMeasure ℝ} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
      (D : Stable.MarkedPRM a P F), Stable.LocalWeakSolution D γ μ X u →
      Stable.LocalWeakSolution D γ ν Y v →
      Sections P F Φ X Y u v (SHEClosed.Joint.scaling a.val γ) ρ ε C := by
  obtain ⟨B,hB,est⟩ := local_error_jump.{w,z} a hg q he
  refine ⟨B,hB,?_⟩
  intro S mS Q ip L r c μ ν X Y u v D hx hy
  by_cases hz : μ = 0 ∨ ν = 0
  · exact zero_sections (stable_paths hx) (stable_paths hy)
      (stableFirst hx) (stableFirst hy) (stableMassVariation hx).1
      (stableMassVariation hy).1 hz (l16_jump (δ:=a) q hg).1.at_zero he _ _ _
  · exact est D ((stable_iff (fun a => hz (Or.inl a))).mpr hx)
      ((stable_iff (fun a => hz (Or.inr a))).mpr hy)

end CriticalGeometry.DF5.Original
end
