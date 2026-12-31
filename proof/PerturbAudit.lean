import CertPerturbOnly
open MeasureTheory Real Unified.Theory07
namespace CertPerturbOnly
noncomputable section
variable {n : ℝ → ℝ}
theorem paper_perturb_support {q β p b τ u a : ℝ}
    (hn : MemLp n 2 (volume : Measure ℝ)) (hn0 : ∀ᵐ t ∂volume, 0 ≤ n t)
    (hi : Integrable n) (h1 : (∫ t, n t) = 1) (_hm : Integrable (fun t => t^2*n t))
    (hb : 0 < b) (hq : 0 ≤ q) (hqb : q ≤ β) (hbp : β ≤ p) (hp : p ≤ 1/2)
    (ht : 0 < τ) (hu : 0 < u) (hy : τ*u < 1) (hs : linSlope p (τ*u) ≤ 1)
    (ha : 0 ≤ a) :
    let η := 1-τ*u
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
    0 < η ∧ (2*η-η^2)*C - 2*η*τ*V ≤
      M*((1-τ*r)^2 + τ^2*(B-2*u*r+u^2)/(2*(1-τ*u))) + s*(∫ t, n t^2) -
      s*phiZero*(a*(linSlope p (τ*u)*r-linOffset p (τ*u) u)-G*Lzero a q p) := by
  exact ⟨sub_pos.mpr hy, paper_perturb hn hn0 hi h1 _hm hb hq hqb hbp hp ht hu hy hs (sub_pos.mpr hy).le ha⟩

#check paper_perturb
#check paper_perturb_support
#check cert_support_test
#print law
#print baseP
#print height
#print linSlope
#print linOffset
#print Lzero
#print endpointCost
#print zeta
#print gauss
#print phiZero
#print Unified.Theory02.energy
#print CertOrdinary.potential
#print axioms paper_perturb
#print axioms paper_perturb_support
#print axioms cert_support_test
#print axioms zeta_zero
end
end CertPerturbOnly
