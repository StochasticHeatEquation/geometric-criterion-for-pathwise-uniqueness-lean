import Gauss6
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
def stats (n μ : Measure ℝ) (ν : ℝ → ℝ) : Stats where
  G := G n
  C := C n
  r := μ.real univ
  H := ∫ t, g t ∂μ
  V := ∫ t, f n t ∂μ
  U := ∫ t, ∫ s, (119/100)*|t-s| * Unified.Theory08.K t s ∂n ∂n
  D := ∫ t, ν t ^ 2
  m := ∫ t, t^2 ∂n
  u := (∫ t, t ∂n)^2
  T := ∫ t, t^2*g t ∂n
variable (A : Suite)
theorem affine2 (n μ : Measure ℝ) [IsFiniteMeasure n] [IsFiniteMeasure μ] (a b c : ℝ) :
    (∫ t, a + b*f n t + c*g t ∂μ) =
    μ.real univ*a + b*(∫ t, f n t ∂μ) + c*(∫ t, g t ∂μ) := by
  have hi : Integrable (fun t => a + b*f n t) μ := (integrable_const _).add ((f_int n).const_mul _)
  rw [integral_add hi (g_int.const_mul _),
    integral_add (integrable_const _) ((f_int n).const_mul _),integral_const_mul,integral_const_mul,
    integral_const,smul_eq_mul]
theorem gaussian_integral (hz : 0 < z) (ha : P.α = 2)
    (n μ : Measure ℝ) [IsFiniteMeasure n] [IsFiniteMeasure μ] (ν : ℝ → ℝ) :
    Unified.Theory08.gaussian μ (P.test A) z n = P.relativeNoise A (stats n μ ν) P.Tzero z := by
  unfold Unified.Theory08.gaussian
  simp_rw [P.atomicG A hz n]
  rw [affine2 n μ,Tzero,if_pos ha]
  unfold relativeNoise noise
  rw [P.edge.mp ha,ha,← delta_twice (P.sharp_dd A.s hz),← delta_twice (P.sharp_dd A.j hz),
    ← delta_twice (P.sharp_dd A.w hz)]
  simp only [stats,id_eq,show δ = delta from rfl]
  ring
def mu (ν : ℝ → ℝ) := ac (fun t => ν t * P.ζ ν t)
theorem mu_int {ν : ℝ → ℝ} (hm : Measurable ν) (hp : ∀ t, 0 ≤ ν t) (u : ℝ → ℝ) :
    (∫ t, ν t * P.ζ ν t * u t) = ∫ t, u t ∂P.mu ν := by
  have hf : 0 < φ := by unfold φ; positivity
  symm
  apply ac_int
  · unfold ζ g;fun_prop
  intro t
  have h := hp t
  unfold ζ g
  positivity
theorem gaussian_scaled {h x : ℝ} {ρ : ℝ → ℝ} (hh : 0 < h) (hz : 0 < z)
    (hr : Measurable ρ) (hp : ∀ y, 0 ≤ ρ y)
    (he : (∫ y, P.weight h x y ∂ac ρ) = z) (ha : P.α = 2)
    [IsFiniteMeasure (P.mu (P.dens h x z ρ))] :
    h * P.physG A h x ρ = P.scale z * P.relativeNoise A
      (stats (P.law h x ρ) (P.mu (P.dens h x z ρ)) (P.dens h x z ρ)) P.Tzero z := by
  have := P.law_prob hh hz he
  rw [P.gauss_physical A hh hz hp he ha,P.mu_int (P.dens_m h x z hr) (P.dens_p hh hz hp x)
    (fun t => rightD (rightD (relative (P.test A) z (P.law h x ρ) t)) 0)]
  exact congrArg (P.scale z * ·) (P.gaussian_integral A hz ha _ _ _)
#print axioms gaussian_scaled
end Gen.Par
