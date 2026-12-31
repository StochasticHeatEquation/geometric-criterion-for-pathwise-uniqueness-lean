import ActualSign
import Unified.Theory08.StateNoise
open CertSign Real MeasureTheory Set SHEUnified.R1
noncomputable section
namespace Gen
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
structure Par where
  α : ℝ
  j : ℝ
  k : ℝ
  a1 : 1 < α
  a2 : α ≤ 2
  j1 : 1 ≤ j
  j2 : j < 3*(α-1)/2
  ke : k = (3-α)/(2*(α-j))
  k0 : √(3/2)-1/2 ≤ k
  k1 : k < 1

namespace Par
variable (P : Par)
def β := P.j-1
def d := P.α-P.j
def p := P.α-1
def c := P.d/(1-P.β)
def x₀ := (2*P.k+1)⁻¹
def φ := (√(2*π))⁻¹
def Lambda := Gamma P.p * φ^P.p * P.c^(P.β/2)/(17/25)
def v (z : ℝ) := z^P.d/(P.Lambda+z^P.d)
def Ω (z : ℝ) := (1-P.v z)^6
def RB := R P.p P.d
def sharp (b : ℝ → ℝ) (z : ℝ) := P.Ω z * P.RB b (P.v z)
def H (b : ℝ → ℝ) (z : ℝ) := ∫ t in (0:ℝ)..z, P.sharp b t
def N (b : ℝ → ℝ) (v : ℝ) := (17/25)*(1-v)*b v/v
theorem dlow : 1/2 < P.d := by unfold d; linarith [P.j2,P.a2]
theorem dp : 0 < P.d := by linarith [P.dlow]
theorem pp : 0 < P.p := sub_pos.mpr P.a1
theorem cp : 0 < P.c := by
  unfold c β
  exact div_pos P.dp (by linarith [P.j2,P.a2])
theorem lp : 0 < P.Lambda := by
  have hp := Gamma_pos_of_pos P.pp
  have hc := P.cp
  unfold Lambda φ
  positivity
theorem beta : P.β ∈ Icc (0:ℝ) (1/2) := by
  unfold β
  constructor <;> linarith [P.j1,P.j2,P.a2]
theorem driftScale : 2*P.k*P.d = 3-P.α := by
  have h := P.dp
  change 2*P.k*P.d = _
  rw [show P.k = (3-P.α)/(2*P.d) from P.ke]
  field_simp
theorem xmem : P.x₀ ∈ Icc (1/3:ℝ) (1633/4000) := by
  have hl : 244948/100000 ≤ 2*P.k+1 := by
    have h := Real.sq_sqrt (show (0:ℝ) ≤ 3/2 by norm_num)
    have g : (122474:ℝ)/100000 ≤ √(3/2) := by nlinarith [Real.sqrt_nonneg (3/2)]
    linarith [P.k0]
  have hp : 0 < 2*P.k+1 := by linarith
  unfold x₀
  rw [inv_eq_one_div]
  exact ⟨(le_div_iff₀ hp).mpr (by linarith [P.k1]),(div_le_iff₀ hp).mpr (by linarith)⟩
theorem deq : (2-P.β)*P.x₀ = P.d := by
  have h : 0 < 2*P.k+1 := by linarith [P.k0,Real.sqrt_pos.mpr (show (0:ℝ)<3/2 by norm_num)]
  unfold x₀
  rw [← div_eq_mul_inv,div_eq_iff h.ne']
  unfold β
  have e := P.driftScale
  unfold d at *
  nlinarith
theorem peq : P.d+P.β=P.p := by unfold d β p;ring
theorem edge : P.α = 2 ↔ P.p = 1 := by unfold p;constructor <;> intro h <;> linarith
theorem kernel : paperKernel P.x₀ P.β = K P.p P.d := by
  funext s
  unfold paperKernel K
  dsimp only
  rw [P.deq,P.peq,neg_sub]
theorem vr {z : ℝ} (hz : 0 ≤ z) : P.v z ∈ Icc (0:ℝ) 1 := by
  have h := P.lp
  unfold v
  exact ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith)⟩
theorem vp {z : ℝ} (hz : 0 < z) : 0 < P.v z := by
  have h := P.lp
  unfold v
  positivity
theorem om {z : ℝ} (hz : 0 ≤ z) : 0 ≤ P.Ω z ∧ P.Ω z ≤ 1 :=
  ⟨by unfold Ω; positivity,pow_le_one₀ (sub_nonneg.mpr (P.vr hz).2) (by linarith [(P.vr hz).1])⟩
#print axioms kernel
#print axioms xmem
end Par
end Gen
