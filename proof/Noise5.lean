import Tests5
open CertSign Real MeasureTheory Set SHEUnified.R1 Filter
open scoped Topology ContDiff
noncomputable section
namespace Gen.Par
set_option maxHeartbeats 2300000
set_option maxRecDepth 8192
variable (P : Gen.Par) {z v : ℝ} {b : ℝ → ℝ}

def δ (f : ℝ → ℝ) (x : ℝ) := x * deriv f x
def base (b : ℝ → ℝ) (x : ℝ) := Gamma P.p * P.Ω x * b (P.v x)
def scale (x : ℝ) := x^(1-P.d) * φ^P.p * P.c^(P.β/2)
theorem baseδ (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    δ (P.base b) z = P.d * P.base (D b) z := by
  have h := (P.pulse_diff (hb.differentiable (by simp)) hz 0).const_mul (Gamma P.p)
  have e (b : ℝ → ℝ) : P.base b = fun x => Gamma P.p * P.pulse b x 0 := by
    funext x
    simp [base,pulse,shift,den,arg,mul_assoc]
  rw [δ,e,h.deriv,e]
  field_simp

theorem factor (hz : 0 < z) (b : ℝ → ℝ) :
    P.scale z * P.base b z = z * P.Ω z * N b (P.v z) := by
  have u := P.lp
  have w : 0 < z^P.d := by positivity
  have e : Gamma P.p * φ^P.p * P.c^(P.β/2) = (17/25)*P.Lambda := by unfold Lambda;ring
  calc
    _ = z/z^P.d * (Gamma P.p * φ^P.p * P.c^(P.β/2)) * P.Ω z * b (P.v z) := by
      rw [scale,base,rpow_sub hz,rpow_one]
      ring
    _ = _ := by
      rw [e,N,v]
      field_simp
      ring

def Inverts (T : (ℝ → ℝ) → ℝ → ℝ) (b : ℝ → ℝ) : Prop :=
  EqOn (T (P.sharp b)) (P.base b) (Ioi 0)

theorem jets {T : (ℝ → ℝ) → ℝ → ℝ} (h : P.Inverts T b) (hb : ContDiff ℝ ∞ b) (hz : 0 < z) :
    P.scale z * T (P.sharp b) z = z * P.Ω z * N b (P.v z) ∧
    P.scale z * δ (T (P.sharp b)) z = z * P.Ω z * (P.d*N (D b) (P.v z)) ∧
    P.scale z * δ (δ (T (P.sharp b))) z = z * P.Ω z * (P.d^2*N (D (D b)) (P.v z)) := by
  have e {x : ℝ} (hx : 0 < x) : δ (T (P.sharp b)) x = P.d * P.base (D b) x := by
    have he : T (P.sharp b) =ᶠ[𝓝 x] P.base b := mem_of_superset (Ioi_mem_nhds hx) (fun _ ht => h ht)
    rw [← P.baseδ hb hx,δ,δ,he.deriv_eq]
  refine ⟨by rw [h hz,P.factor hz],by rw [e hz,mul_left_comm,P.factor hz];ring,?_⟩
  have he : δ (T (P.sharp b)) =ᶠ[𝓝 z] (fun x => P.d * P.base (D b) x) :=
    mem_of_superset (Ioi_mem_nhds hz) (fun _ hx => e hx)
  have hd : DifferentiableAt ℝ (P.base (D b)) z := by
    have g := (P.pulse_diff ((Ds hb).differentiable (by simp)) hz 0).const_mul (Gamma P.p)
    unfold base
    simpa [base,pulse,shift,den,arg,mul_assoc] using g.differentiableAt
  have u := P.baseδ (Ds hb) hz
  unfold δ at *
  rw [he.deriv_eq,deriv_const_mul _ hd]
  calc
    _ = P.d * (P.scale z * (z * deriv (P.base (D b)) z)) := by ring
    _ = _ := by rw [u,mul_left_comm (P.scale z),P.factor hz];ring
#print axioms jets
end Gen.Par
