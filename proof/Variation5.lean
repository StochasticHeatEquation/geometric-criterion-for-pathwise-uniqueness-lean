import Noise5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

structure Stats where
  G : ℝ
  C : ℝ
  r : ℝ
  H : ℝ
  V : ℝ
  U : ℝ
  D : ℝ
  m : ℝ
  u : ℝ
  T : ℝ

theorem gaussian (h : P.α = 2) (b : ℝ → ℝ) : P.Inverts id b := by
  intro x _
  have e : CertSign.K P.p P.d = 0 := by funext s;simp [CertSign.K,P.edge.mp h]
  simp only [id_eq,sharp,RB,R,e,base]
  simp [P.edge.mp h]

variable (A : Suite) (M : Stats)
def noise (s1 s2 b1 j0 j1 j2 w1 w2 : ℝ) :=
  M.r*(s1+s2) - M.r*b1 + P.α*P.p*M.r*j0 +
  M.r*M.C*(P.α*P.p*j0-(P.α+P.p)*j1+j2) - 2*P.α*M.V*(P.p*j0-j1) +
  M.r*M.G*(w2-P.p*w1)+P.α*M.H*w1

def relativeNoise (T : (ℝ → ℝ) → ℝ → ℝ) (z : ℝ) :=
  P.noise M (δ (T (P.sharp A.S)) z) (δ (δ (T (P.sharp A.S))) z)
    (δ (T (P.sharp A.B)) z) (T (P.sharp A.J) z) (δ (T (P.sharp A.J)) z)
    (δ (δ (T (P.sharp A.J))) z) (δ (T (P.sharp A.W)) z) (δ (δ (T (P.sharp A.W))) z)
def noiseN (v : ℝ) :=
  P.noise M (P.d*N (D A.S) v) (P.d^2*N (D (D A.S)) v) (P.d*N (D A.B) v)
    (N A.J v) (P.d*N (D A.J) v) (P.d^2*N (D (D A.J)) v)
    (P.d*N (D A.W) v) (P.d^2*N (D (D A.W)) v)

theorem reduceNoise (hz : 0 < z) (T : (ℝ → ℝ) → ℝ → ℝ)
    (hs : P.Inverts T A.S) (hb : P.Inverts T A.B) (hj : P.Inverts T A.J) (hw : P.Inverts T A.W) :
    P.scale z * P.relativeNoise A M T z = z * P.Ω z * P.noiseN A M (P.v z) := by
  obtain ⟨_,s1,s2⟩ := P.jets hs A.s hz
  obtain ⟨_,b1,_⟩ := P.jets hb A.hB hz
  obtain ⟨j0,j1,j2⟩ := P.jets hj A.j hz
  obtain ⟨_,w1,w2⟩ := P.jets hw A.w hz
  unfold relativeNoise noiseN noise
  linear_combination M.r*(s1+s2) - M.r*b1 + P.α*P.p*M.r*j0 +
    M.r*M.C*(P.α*P.p*j0-(P.α+P.p)*j1+j2) - 2*P.α*M.V*(P.p*j0-j1) +
    M.r*M.G*(w2-P.p*w1)+P.α*M.H*w1
#print axioms gaussian
#print axioms reduceNoise
end Gen.Par
