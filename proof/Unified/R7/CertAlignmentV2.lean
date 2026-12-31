import PaperSquares
import Unified.Theory07.Perturb
import Unified.R7.CertMomentsV2

open MeasureTheory Real
open Unified.Theory07
namespace CertAlignment
noncomputable section

def law (n : ℝ → ℝ) := volume.withDensity (fun t => ENNReal.ofReal (n t))

variable {n : ℝ → ℝ}

theorem read_avg (hn : Density n) (g : ℝ → ℝ) :
    (∫ t, g t ∂law n) = avg n g := by
  rw [law,integral_withDensity_eq_integral_toReal_smul₀
    hn.integrable.aemeasurable.ennreal_ofReal (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [hn.nonneg] with t ht
  rw [ENNReal.toReal_ofReal ht,smul_eq_mul]

theorem read_f (hn : Density n) (l : ℝ) :
    CertOrdinary.potential l (law n) = potential l n := by
  funext t
  rw [CertOrdinary.potential,read_avg hn]
  unfold avg potential kernel
  simp only [mul_comm (n _)]

theorem read_C (hn : Density n) (l : ℝ) :
    Unified.Theory02.energy l (law n) = interaction l n n := by
  change (∫ t, CertOrdinary.potential l (law n) t ∂law n) = _
  rw [read_f hn,read_avg hn]
  rfl

theorem read_V (hn : Density n) (l : ℝ) (z : ℝ → ℝ) :
    (∫ t, z t * CertOrdinary.potential l (law n) t ∂law n) = coupling l n z := by
  rw [read_f hn,read_avg hn]
  simp only [avg,coupling,mul_assoc]

theorem paper_perturb {q β p b τ u a η : ℝ}
    (hn : MemLp n 2 (volume : Measure ℝ)) (hn0 : ∀ᵐ t ∂volume, 0 ≤ n t)
    (hi : Integrable n) (h1 : (∫ t, n t) = 1) (_hm : Integrable (fun t => t^2*n t))
    (hb : 0 < b) (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p) (hp : p ≤ 1/2)
    (ht : 0 < τ) (hu : 0 < u) (hy : τ*u < 1) (hs : linSlope p (τ*u) ≤ 1)
    (he : 0 ≤ η) (ha : 0 ≤ a) :
    let μ := law n
    let l : ℝ := 119/100
    let z := zeta phiZero β n
    let C := Unified.Theory02.energy l μ
    let V := ∫ t, z t * CertOrdinary.potential l μ t ∂μ
    let r := ∫ t, z t ∂μ
    let B := ∫ t, z t ^ 2 ∂μ
    let G := ∫ t, gauss t ∂μ
    let s := (2/l)/(1+b^2)
    let M := (b^2/(1+b^2))/(1+(π-arctan b)/b)
    (2*η-η^2)*C - 2*η*τ*V ≤
      M*((1-τ*r)^2 + τ^2*(B-2*u*r+u^2)/(2*(1-τ*u))) + s*(∫ t, n t^2) -
      s*phiZero*(a*(linSlope p (τ*u)*r-linOffset p (τ*u) u)-G*Lzero a q p) := by
  have hd : Density n := ⟨hn0,hi,h1,hn.integrable_mul hn⟩
  have hl : (0:ℝ) < 119/100 := by norm_num
  have H := cert_perturb hb hl phiZero_pos hd hq hqb hbp hp ht hu hy hs he ha
  dsimp only at H ⊢
  rw [read_C hd, read_V hd,read_avg hd,read_avg hd,read_avg hd,div_div (2:ℝ) (119/100) (1+b^2)]
  rw [sharp_test_coeff hb hl] at H
  exact H

theorem paper_QZ {β : ℝ} (hd : Density n) (hβ : 0 ≤ β) (hb : β ≤ 1/2) :
    let μ := law n
    let z := zeta phiZero β n
    let r := ∫ t, z t ∂μ
    let B := ∫ t, z t^2 ∂μ
    let Q := ∫ t, z t^2 / gauss t ∂μ
    let G := ∫ t, gauss t ∂μ
    let Z := ∫ t, gauss t * (1-gauss t) ∂μ
    r^2 ≤ B ∧ B ≤ Q ∧ Q ≤ r+diag n/phiZero ∧ r+diag n/phiZero ≤ r+3*diag n ∧
      0 ≤ Z ∧ Z ≤ G ∧ Z ≤ 1/4 ∧ G^2 ≤ G-Z := by
  dsimp only
  simp only [read_avg hd]
  obtain ⟨_,h1,h2,h3,h4⟩ := CertMoments.q_chain hd hβ hb
  exact ⟨h1,h2,h3,h4,CertMoments.z_bounds hd⟩

#check CertOrdinary.paper_squares
#check paper_perturb
#print axioms paper_perturb
#print axioms paper_QZ
end
end CertAlignment

