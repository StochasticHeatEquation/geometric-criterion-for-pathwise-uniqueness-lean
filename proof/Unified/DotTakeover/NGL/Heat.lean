import Unified.DotTakeover.NGL.Bounds
noncomputable section
open Set Filter Topology MeasureTheory ProbabilityTheory SheTheorem Polynomial
open scoped NNReal ENNReal
namespace Unified.NGL
open Theory09
open Unified.DotTakeover.ShapeGenerator
open Unified.DotTakeover.ShapeTransform

variable {x₀ β c h k x : ℝ} {p : Polynomial ℝ} {i : Fin 4}
    {K U : ℝ → ℝ → ℝ} {R : ℕ → ℝ → ℝ → ℝ} {ρ : FiniteMeasure ℝ}

def dz (w : ℝ → ℝ) (ρ : FiniteMeasure ℝ) := (1/2:ℝ) * Gaussian.pair ρ (deriv (deriv w))

def baseHeat (B : ℝ → ℝ) (i : Fin 4) (c h k x : ℝ) (K : ℝ → ℝ → ℝ)
    (ρ : FiniteMeasure ℝ) :=
  heatChain B (deriv B) (Z h k x ρ) (L c h k x ρ) (Q h k x K ρ)
    (dz (weight h k x) ρ) (dz (NG.profile c h k x) ρ) 0 i

def flag (i : Fin 4) := (![0,0,1,0] : Fin 4 → ℝ) i

theorem heat_split (B : ℝ → ℝ) (z l q r s v : ℝ) (i : Fin 4) :
    heatChain B (deriv B) z l q r s v i =
      heatChain B (deriv B) z l q r s 0 i + flag i * (B z/z*v) := by
  fin_cases i <;> simp [heatChain,flag]

theorem chain (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ) (z : NG.Vec 3)
    (hz : 0 < z 0) (d : NG.Vec 3) (i : Fin 4) :
    let B := Bsharp x₀ β p
    NG.directional (NG.four B i) z d =
      heatChain B (deriv B) (z 0) (z 1) (z 2) (d 0) (d 1) (d 2) i :=
  (original_heat_chain hx hβ p hz (z 1) (z 2) (d 0) (d 1) (d 2) i).deriv

theorem actual_heat_eq (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (c : ℝ) (K : ℝ → ℝ → ℝ) (hz : 0 < Z h k x ρ) (i : Fin 4) :
    let B := Bsharp x₀ β p
    NG.shapeHeat B i c h k x K ρ = baseHeat B i c h k x K ρ +
      flag i * (B (Z h k x ρ)/Z h k x ρ * NG.slotSum (weightedKernel h k x K) ρ) := by
  intro B
  have h' := chain hx hβ p (NG.readThree (weight h k x) (NG.profile c h k x)
    (weightedKernel h k x K) ρ) hz
    (NG.heatThree (weight h k x) (NG.profile c h k x) (weightedKernel h k x K) ρ) i
  exact h'.trans (heat_split B _ _ _ _ _ _ i)

theorem Approx.heat (ht : Approx R K) (hh : 0 < h) (c k x : ℝ) (B : ℝ → ℝ)
    (i : Fin 4) (ρ : FiniteMeasure ℝ) :
    Tendsto (fun n => baseHeat B i c h k x (R n) ρ) atTop
      (𝓝 (baseHeat B i c h k x K ρ)) := by
  let f := fun q : ℝ => heatChain B (deriv B) (Z h k x ρ) (L c h k x ρ) q
    (dz (weight h k x) ρ) (dz (NG.profile c h k x) ρ) 0 i
  have hf : Continuous f := by
    fin_cases i <;> simp [f,heatChain] <;> fun_prop
  exact (hf.tendsto _).comp (ht.q hh k x ρ)

theorem dz_bound {w : ℝ → ℝ} (hw : NG.Test w) :
    ∃ A, 0 ≤ A ∧ ∀ ρ : FiniteMeasure ℝ, ‖dz w ρ‖ ≤ A*ρ.mass := by
  obtain ⟨_,A,hA,ha⟩ := hw
  refine ⟨A,hA,fun ρ => ?_⟩
  rw [dz,norm_mul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans
    (Clock.pairing_bound (g := deriv (deriv w)) (fun y => (ha y).2.2) ρ)

set_option maxHeartbeats 800000 in
theorem heat_bound (hx : x₀ ∈ Icc (1/3:ℝ) (1/√6))
    (hβ : β ∈ Icc 0 ((1-2*x₀)/(1-x₀))) (p : Polynomial ℝ)
    (hc : 0 < c) (hh : 0 < h) (k x : ℝ) (n : ℕ) {d : ℝ} (hd : 0 < d) (i : Fin 4) :
    ∃ D : ℝ, ∀ K, Good K → ∀ (ρ : FiniteMeasure ℝ), (ρ.mass:ℝ) ≤ n → d ≤ Z h k x ρ →
      ‖baseHeat (Bsharp x₀ β p) i c h k x K ρ‖ ≤ D := by
  let w := weight h k x
  let v := NG.profile c h k x
  have hw : NG.Test w := NG.Test.heat hh k x
  have hv : NG.Test v := hw.mul (NG.Test.bellAt c h x)
  obtain ⟨A,hA,ha⟩ := dz_bound hw
  obtain ⟨C,hC,hb⟩ := dz_bound hv
  obtain ⟨W,hW,_,hw'⟩ := mass_bound hh k x
  obtain ⟨hB,hm,hi,_⟩ := Bsharp_regular hx hβ p
  obtain ⟨ψ,hψ,he⟩ := NG.extend_positive (NG.four_smooth hB hm hi i) hd
  let M := W*n
  let N := max M (M^2)
  have hM : 0 ≤ M := by unfold M; positivity
  have hN : 0 ≤ N := hM.trans (le_max_left ..)
  obtain ⟨D,hD⟩ := (isCompact_closedBall (0 : NG.Vec 3) N).exists_bound_of_continuousOn
    (NG.first_cont hψ).continuous.continuousOn
  refine ⟨|D| * (A*n+C*n),fun K hK ρ hρ hz => ?_⟩
  let z := NG.readThree w v (weightedKernel h k x K) ρ
  let r : NG.Vec 3 := ![dz w ρ,dz v ρ,0]
  have hz' := (hw' ρ).2.trans (mul_le_mul_of_nonneg_left hρ hW)
  obtain ⟨hl,hq,_⟩ := law_bound hc hh k x hK ρ 0
  have hnorm : ‖z‖ ≤ N := by
    apply (pi_norm_le_iff_of_nonneg hN).mpr
    intro j
    fin_cases j
    · exact (abs_of_nonneg (hw' ρ).1).le.trans (hz'.trans (le_max_left ..))
    · exact hl.trans (hz'.trans (le_max_left ..))
    · exact hq.trans ((pow_le_pow_left₀ (hw' ρ).1 hz' 2).trans (le_max_right ..))
  have hr : ‖r‖ ≤ A*n+C*n := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro j
    fin_cases j
    · exact (ha ρ).trans ((mul_le_mul_of_nonneg_left hρ hA).trans
        (le_add_of_nonneg_right (by positivity)))
    · exact (hb ρ).trans ((mul_le_mul_of_nonneg_left hρ hC).trans
        (le_add_of_nonneg_left (by positivity)))
    · change ‖(0:ℝ)‖ ≤ _
      rw [norm_zero]; positivity
  have hdir : NG.directional ψ z r = baseHeat (Bsharp x₀ β p) i c h k x K ρ :=
    (NG.directional_congr (he z hz) r).trans (chain hx hβ p z (hd.trans_le hz) r i)
  rw [← hdir,NG.directional,NG.directional_eq hψ]
  exact ((fderiv ℝ ψ z).le_opNorm r).trans
    (mul_le_mul ((hD z (by simpa using hnorm)).trans (le_abs_self _)) hr (norm_nonneg _) (abs_nonneg _))

end Unified.NGL
