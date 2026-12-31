import Jet7
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

open Unified.Theory08
variable (α : Unified.Stable.Index)

def B0 (B : Polynomial ℝ) := P.Tzero (P.sharp (ev B))
def B1 (B : Polynomial ℝ) := δ (P.B0 B)
def B2 (B : Polynomial ℝ) := δ (P.B1 B)
theorem reduce7 (ha : α.val = P.α) (hz : 0 < z) (B : Polynomial ℝ)
    {a c e : ℝ} {u : ℝ → ℝ} (h : StableFormula α (P.sharp (ev B)) z a c e u) :
    levy α u = a * P.B2 B z + (P.α*c-P.p*a)*P.B1 B z + e*P.α*P.p*P.B0 B z := by
  rw [P.reduced α hz (b := ev B) (polySmooth B) _ _ _ _ h,P.Tident α ha,ha]
  unfold B2 B1 B0 p
  rw [P.jet2 hz,P.jet1 hz]
  ring
variable (s j w b₀ f₀ : Polynomial ℝ) (hj : j.eval 0 = 0)
theorem raw7 (ha : α.val = P.α) (hz : 0 < z)
    (n : Measure ℝ) [IsFiniteMeasure n] (t : ℝ) :
    P.raw (suiteOf s j w b₀ f₀ hj) α z n t =
    (P.B1 s z+P.B2 s z-P.B1 b₀ z + P.α*P.p*P.B0 j z +
      C n*(P.α*P.p*P.B0 j z-(P.α+P.p)*P.B1 j z+P.B2 j z) +
      G n*(P.B2 w z-P.p*P.B1 w z)) +
      (-2*P.α*(P.p*P.B0 j z-P.B1 j z))*f n t+(P.α*P.B1 w z)*g t := by
  obtain ⟨hs,hw,hj'⟩ := P.rawtests (suiteOf s j w b₀ f₀ hj) α hz n t
  have h1 := P.reduce7 α ha hz s hs
  have h2 := P.reduce7 α ha hz j hj'
  have h3 := P.reduce7 α ha hz w hw
  have h4 := P.primitive7 α hz ha b₀ n t
  change levy α (relative (primitive (P.sharp (ev b₀))) z n t) = P.B1 b₀ z at h4
  unfold raw
  rw [h1,h2,h3]
  have h4' : levy α (relative (primitive (P.sharp (suiteOf s j w b₀ f₀ hj).B)) z n t) =
      P.B1 b₀ z := h4
  rw [h4']
  unfold p
  ring
theorem integrated7 (ha : α.val = P.α) (hz : 0 < z)
    (n μ : Measure ℝ) [IsFiniteMeasure n] [IsFiniteMeasure μ] (ν : ℝ → ℝ) :
    (∫ t, P.raw (suiteOf s j w b₀ f₀ hj) α z n t ∂μ) =
      P.relativeNoise (suiteOf s j w b₀ f₀ hj) (stats n μ ν) P.Tzero z := by
  simp_rw [P.raw7 α s j w b₀ f₀ hj ha hz n]
  rw [affine2 n μ]
  simp only [relativeNoise,noise,stats,B2,B1,B0,suiteOf,show ev = (fun B : Polynomial ℝ => fun x => B.eval x) from rfl]
  ring
#print axioms integrated7
end Gen.Par
