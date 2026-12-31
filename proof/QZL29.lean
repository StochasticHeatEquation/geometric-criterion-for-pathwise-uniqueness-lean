import QZMatch
import Shape8

/-! Literal connection to the deterministic certificate statement.
All eight continuous extensions and the same density vector are used. -/
noncomputable section
open MeasureTheory Set
namespace Unified.QuantZoom
open Gen.Par (ev)
open L29Shape (asFun Quotients ShapeStatement)
open SHEUnified.Group24.R7Support (vec)
open Theory07 (avg interaction gauss zeta phiZero coupling diag kernel)
open Theory07.Grid (pairDistance)
open Local17.Physical (Law powerIndex)
open SHEUnified.Group12 (PaperWitness)
set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
universe v
variable {α j k γ ρ : ℝ} {K : Law} {H : FiniteMeasure ℝ → ℝ} {G : Measure ℝ → ℝ}

theorem eval_sum (P Q : Polynomial ℝ) :
    asFun P + asFun Q = asFun (P+Q) := by
  funext v
  exact (Polynomial.eval_add (p:=P) (q:=Q) (x:=v)).symm

theorem eval_derivative (P : Polynomial ℝ) : CertSign.D (asFun P) = asFun (diffP P) :=
  D_eval P

theorem literal_R (r : Regime α j k) (P : Polynomial ℝ) (v : ℝ) :
    L29Shape.transform ((2*k+1)⁻¹) (j-1) (asFun P) v = R j k P v :=
  match_transform r P v

theorem literal_body (α j k : ℝ) (B : Polys) {q : Fin 8 → ℝ → ℝ}
    (spec : Quotients (asFun B.S) (asFun B.bB) (asFun B.J) (asFun B.P₀) q)
    (v : ℝ) (n : ℝ → ℝ) :
    let y := vec n (β j)
    L29Shape.body (d j k) (shapeC j k) k (k+σ k) (α-1) α (avg n (fun t => t^2))
      (y 1) (y 4) (y 5) (y 6) (y 14) (y 8) (y 9) (y 11) (y 12)
      (R j k B.S v) (R j k (B.bB+B.bF) v) (R j k B.J v) (R j k B.P₀ v)
      (R j k (diffP B.S) v) (R j k (diffP B.bF) v)
      (R j k (diffP B.J) v) (R j k (diffP B.P₀) v) (fun i => q i v) =
      driftForm α j k (σ k) B v n := by
  intro y
  have n0 := match_N j k B.S 1 (by norm_num) (q:=q 0) (spec 0).1 (by
    intro y
    have e := (spec 0).2 y
    change y*q 0 y = (1-y) * (CertSign.D (ev B.S)) y at e
    rw [D_eval] at e
    exact e) v
  have n1 := match_N j k B.S 2 (by norm_num) (q:=q 1) (spec 1).1 (by
    intro y
    have e := (spec 1).2 y
    change y*q 1 y = (1-y) * (CertSign.D (CertSign.D (ev B.S))) y at e
    rw [D_eval, D_eval] at e
    exact e) v
  have n2 := match_N j k B.bB 1 (by norm_num) (q:=q 2) (spec 2).1 (by
    intro y
    have e := (spec 2).2 y
    change y*q 2 y = (1-y) * (CertSign.D (ev B.bB)) y at e
    rw [D_eval] at e
    exact e) v
  have n3 := match_N j k B.J 0 (fun _ => B.zeroJ) (q:=q 3) (spec 3).1 (by
    intro y
    have e := (spec 3).2 y
    change y*q 3 y = (1-y) * (ev B.J) y at e
    exact e) v
  have n4 := match_N j k B.J 1 (by norm_num) (q:=q 4) (spec 4).1 (by
    intro y
    have e := (spec 4).2 y
    change y*q 4 y = (1-y) * (CertSign.D (ev B.J)) y at e
    rw [D_eval] at e
    exact e) v
  have n5 := match_N j k B.J 2 (by norm_num) (q:=q 5) (spec 5).1 (by
    intro y
    have e := (spec 5).2 y
    change y*q 5 y = (1-y) * (CertSign.D (CertSign.D (ev B.J))) y at e
    rw [D_eval, D_eval] at e
    exact e) v
  have n6 := match_N j k B.P₀ 1 (by norm_num) (q:=q 6) (spec 6).1 (by
    intro y
    have e := (spec 6).2 y
    change y*q 6 y = (1-y) * (CertSign.D (ev B.P₀)) y at e
    rw [D_eval] at e
    exact e) v
  have n7 := match_N j k B.P₀ 2 (by norm_num) (q:=q 7) (spec 7).1 (by
    intro y
    have e := (spec 7).2 y
    change y*q 7 y = (1-y) * (CertSign.D (CertSign.D (ev B.P₀))) y at e
    rw [D_eval, D_eval] at e
    exact e) v
  let z := zeta phiZero (β j) n
  have e1 : y 1 = avg n z := rfl
  have e4 : y 4 = (avg n id)^2 := rfl
  have e5 : y 5 = diag n := rfl
  have e6 : y 6 = interaction ℓ n n := rfl
  have e14 : y 14 = pairDistance n := rfl
  have e8 : y 8 = coupling ℓ n z := rfl
  have e9 : y 9 = avg n gauss := rfl
  have e11 : y 11 = avg n (fun t => t^2*gauss t) := rfl
  have e12 : y 12 = avg n (fun t => z t*gauss t) := rfl
  simp only [e1,e4,e5,e6,e14,e8,e9,e11,e12,L29Shape.body,
    n0,n1,n2,n3,n4,n5,n6,n7,driftForm,stationary,A,pairDistance,ℓ,z]
  ring

theorem literal_functional (r : Regime α j k) (B : Polys) {q : Fin 8 → ℝ → ℝ}
    (spec : Quotients (asFun B.S) (asFun B.bB) (asFun B.J) (asFun B.P₀) q)
    (v : ℝ) (n : ℝ → ℝ) :
    L29Shape.functional α j n (asFun B.S) (asFun B.bB) (asFun B.bF) (asFun B.J)
      (asFun B.P₀) q v = driftForm α j k (σ k) B v n := by
  have es : L29Shape.sigma ((2*k+1)⁻¹) k = σ k := by
    simp only [σ,x₀,one_div,L29Shape.sigma]
  simp only [L29Shape.functional,← r.scale,eval_derivative,eval_sum,literal_R r,es]
  have e := literal_body α j k B spec v n
  rw [shapeC,r.d_eq] at e
  exact e

/-- The exact original deterministic shape statement suffices. The sign
part uses a fixed admissible density and the margin uses the input density. -/
theorem physical_shape_of_l29 (r : Regime α j k) (sh : ShapeStatement α j) :
    ∃ B, Shape α j k B := by
  unfold L29Shape.ShapeStatement at sh
  dsimp only at sh
  obtain ⟨S,B,F,J,P,q,ds,db,df,dj,dp,hj,spec,all⟩ := sh
  let b : Polys := ⟨S,B,F,J,P,ds,db,df,dj,dp,hj⟩
  refine ⟨b,?_,?_⟩
  · intro v hv
    obtain ⟨n,hn⟩ := density_exists
    obtain ⟨eq,sg,_⟩ := all v hv n hn.1 hn.2
    simp only [← r.scale,eval_sum,literal_R r] at eq sg
    exact ⟨eq,sg⟩
  intro v hv n hn
  have m := (all v hv n hn.1 hn.2).2.2
  rw [← literal_functional r b spec v n]
  exact m

theorem shape_input_from_l29
    (provide : Regime α (α*γ) (powerIndex α γ) → ShapeStatement α (α*γ)) :
    ShapeInput α γ :=
  fun r => physical_shape_of_l29 r (provide r)

/-- Use just the original shape theorem in the active range. -/
theorem quantitative_return_from_l29 (s : PaperWitness.{v} α γ K ρ H G)
    (provide : Regime α (α*γ) (powerIndex α γ) → ShapeStatement α (α*γ)) :
    ReturnBounds (powerIndex α γ) ρ :=
  quantitative_return_given_shape s (shape_input_from_l29 provide)

/-- The previously checked R9 theorem leaves exactly its original dual
statement. It supplies the polynomials and their endpoint conditions. -/
theorem quantitative_return_given_dual (s : PaperWitness.{v} α γ K ρ H G)
    (dual : L29Shape.DualStatement) :
    (3/4 ≤ powerIndex α γ → powerIndex α γ < 1 → 1-powerIndex α γ < ρ) ∧
    (Real.sqrt (3/2) - 1/2 ≤ powerIndex α γ → powerIndex α γ ≤ 3/4 →
      9*powerIndex α γ - 13/2 < ρ) := by
  apply quantitative_return_from_l29 s
  intro r
  exact L29Shape.certificate_shape dual r.alpha r.top r.jlo r.jhi r.lo r.hi

end Unified.QuantZoom
end
#print axioms Unified.QuantZoom.quantitative_return_given_dual
