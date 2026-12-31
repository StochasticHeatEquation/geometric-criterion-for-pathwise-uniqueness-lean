import Unified.DotTakeover.L40.Defect
import Unified.Theory14.WeakZoom
import JointTransport.Martingale

/-!
The common past is the past of the original physical pair.  The only spectral
input in this file is the part of the witness used for the conditional means.
All observations below, including the initial ones, refer to this same pair.
-/
noncomputable section
open MeasureTheory Set Filter Unified SheTheorem
open scoped Topology NNReal ENNReal
namespace CriticalGeometry.L40
open SHEClosed.Joint (scaling)
open Unified.Theory14
open Unified.JointTransport.Rigidity (Spectral)
set_option maxHeartbeats 1200000
universe w z
local notation "FM" => FiniteMeasure ℝ
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {K : Local17.Physical.Law} {α γ ρ k : ℝ} {Φ : FM → ℝ}
    {μ : FM} {X Y : Paths.Process Ω} {u v : Paths.Field Ω}
    {a b h l r t : ℝ}

/-- Conditional eigenfunction identity at *every* pair of scales, including t = l. -/
theorem restartPairSide (sx : BoundarySolution P F K α γ μ X u)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ)
    (hh : 0 < h) (ht : h ≤ t) (hl : t ≤ l) (x : ℝ) :
    Integrable (atZoom Φ X (scaling α γ) h l x) P ∧
    P[atZoom Φ X (scaling α γ) h l x | F (l-t).toNNReal] =ᵐ[P]
      fun w => (h/t)^ρ * atZoom Φ X (scaling α γ) t l x w :=
  weak_zoom_conditional sx hm q.rho.1 q.rho.2 q.meas q.weight
    (fun b hb hu => q.eigen b ⟨hb,hu⟩) hh ht hl x

/-- The normalized affinity B(v;l,x) is monotone on the entire scale interval. -/
theorem normalizedAffinityMono (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ)
    (hh : 0 < h) (ht : h ≤ t) (hl : t ≤ l) (x : ℝ) :
    zoomAffinity P Φ X Y (scaling α γ) ρ h l x ≤
    zoomAffinity P Φ X Y (scaling α γ) ρ t l x := by
  obtain ⟨sx,sy⟩ := pair.marginals
  have tp := hh.trans_le ht
  let k := scaling α γ
  let f := atZoom Φ X k h l x
  let g := atZoom Φ Y k h l x
  let a := atZoom Φ X k t l x
  let b := atZoom Φ Y k t l x
  let z := fun w => Real.sqrt (f w * g w)
  let Z := fun w => Real.sqrt (a w * b w)
  let d := (l-t).toNNReal
  obtain ⟨i,ef⟩ := restartPairSide sx hm q hh ht hl x
  obtain ⟨j,eg⟩ := restartPairSide sy hm q hh ht hl x
  have iz : Integrable Z P := affinityIntegrable
    (restartPairSide sx hm q tp le_rfl hl x).1
    (restartPairSide sy hm q tp le_rfl hl x).1
    (zoomNonneg q.weight _ _ _ _ _) (zoomNonneg q.weight _ _ _ _ _)
  have bound : P[z | F d] ≤ᵐ[P] fun w => (h/t)^ρ * Z w := by
    filter_upwards [conditionalAffinity i j (zoomNonneg q.weight _ _ _ _ _)
      (zoomNonneg q.weight _ _ _ _ _) (F d),ef,eg] with w hw ex ey
    change P[z | F d] w ≤ Real.sqrt (P[f | F d] w * P[g | F d] w) at hw
    change P[f | F d] w = (h/t)^ρ * a w at ex
    change P[g | F d] w = (h/t)^ρ * b w at ey
    rw [ex,ey,mul_mul_mul_comm,Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity)] at hw
    exact hw
  have le := integral_mono_ae integrable_condExp (iz.const_mul _) bound
  rw [integral_condExp (F.le d),integral_const_mul] at le
  change h^(-ρ) * (∫ w, z w ∂P) ≤ t^(-ρ) * (∫ w, Z w ∂P)
  refine (mul_le_mul_of_nonneg_left le (Real.rpow_nonneg hh.le _)).trans_eq ?_
  rw [Real.rpow_neg hh.le,Real.rpow_neg tp.le,Real.div_rpow hh.le tp.le]
  have hp := (Real.rpow_pos_of_pos hh ρ).ne'
  have pt := (Real.rpow_pos_of_pos tp ρ).ne'
  field_simp

/-- At the terminal scale the two zooms coincide with the deterministic initial zoom. -/
theorem normalizedAffinityInitial (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ) (hl : 0 < l) (x : ℝ) :
    zoomAffinity P Φ X Y (scaling α γ) ρ l l x =
      l^(-ρ) * Φ (zoomState μ l (scaling α γ) x) := by
  obtain ⟨sx,sy⟩ := pair.marginals
  have px := (sx.data hm hl).1.1
  have py := (sy.data hm hl).1.1
  unfold zoomAffinity affinity
  congr 1
  let A := Φ (zoomState μ l (scaling α γ) x)
  have hc : (∫ _ : Ω, A ∂P) = A := by
    rw [integral_const,probReal_univ,one_smul]
  refine Eq.trans (integral_congr_ae ?_) hc
  filter_upwards [px.initial,py.initial] with w hw hv
  simp only [atZoom,sub_self,Real.toNNReal_zero,hw,hv]
  exact Real.sqrt_mul_self (q.weight _).1

/-- A single uniform initial bound on every time window bounded away from zero. -/
theorem initialZoomBound {ν : FM} (ha : 0 < a) (hl : a ≤ l) (hk : 1/2 ≤ k) (x : ℝ) :
    wide 128 (zoomState ν l k x) ≤ capAt ν k a := by
  have hp := Real.rpow_le_rpow_of_nonpos ha hl (by linarith : -k-1/2 ≤ 0)
  exact (zoomWideMass _ (ha.trans_le hl) k x).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hp measureReal_nonneg) (heatKernel_nonneg _ _)))

theorem normalizedAffinityBound (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ)
    (ha : 0 < a) (hl : a ≤ l) (hh : 0 < h) (ht : h ≤ l) (x : ℝ) :
    0 ≤ zoomAffinity P Φ X Y (scaling α γ) ρ h l x ∧
    zoomAffinity P Φ X Y (scaling α γ) ρ h l x ≤
      a^(-ρ) * capAt μ (scaling α γ) a := by
  have law : Local17.Physical.actualLaw.{w} K α γ := by
    rcases pair with ⟨W,sx,_,rfl,rfl⟩ | ⟨d,N,sx,_,rfl,rfl⟩
    · exact Local17.Physical.white_actual_law sx.admissible
    · exact Local17.Physical.jump_actual_law (a := d) sx.admissible
  refine ⟨mul_nonneg (Real.rpow_nonneg hh.le _) (integral_nonneg fun _ => Real.sqrt_nonneg _),
    (normalizedAffinityMono pair hm q hh ht le_rfl x).trans ?_⟩
  rw [normalizedAffinityInitial pair hm q (ha.trans_le hl) x]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos ha hl (neg_nonpos.mpr q.rho.1.le))
    ((q.weight _).2.trans (initialZoomBound ha hl (Local17.Physical.power_half law) x))
    (q.weight _).1 (Real.rpow_nonneg ha.le _)

/-- This is the exact local-error variable, conditioned at s - 400h.
The equality uses (402h)^(-ρ) as in the proof in the manuscript. -/
theorem actualDrop (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ)
    (hh : 0 < h) {s : ℝ} (hs : 400*h < s) (x : ℝ) :
    let k := scaling α γ
    let D := localDefect P F Φ X Y k ρ h s x
    let B := fun r => zoomAffinity P Φ X Y k ρ r (s+2*h) x
    Integrable D P ∧ (0 ≤ᵐ[P] D) ∧
      (402*h)^(-ρ) * (∫ w, D w ∂P) = B (402*h) - B h := by
  intro k D B
  obtain ⟨sx,sy⟩ := pair.marginals
  have hn : h ≤ 402*h := by linarith
  have hc : 0 < 402*h := by positivity
  have hl : 402*h ≤ s+2*h := by linarith
  obtain ⟨i,ex⟩ := restartPairSide sx hm q hh hn hl x
  obtain ⟨j,ey⟩ := restartPairSide sy hm q hh hn hl x
  obtain ⟨ig,pos,eq⟩ := zoomDefect (F := F) i j
    (restartPairSide sx hm q hc le_rfl hl x).1 (restartPairSide sy hm q hc le_rfl hl x).1
    (zoomNonneg q.weight _ _ _ _ _) (zoomNonneg q.weight _ _ _ _ _)
    (zoomNonneg q.weight _ _ _ _ _) (zoomNonneg q.weight _ _ _ _ _)
    (s+2*h-402*h).toNNReal hh ex ey
  unfold D
  rw [localDefect_eq]
  refine ⟨ig,pos,?_⟩
  change (∫ w, zoomLoss P F Φ X Y k ρ h (s+2*h) x w ∂P) / h^ρ =
    (402:ℝ)^ρ * (B (402*h) - B h) at eq
  rw [Real.rpow_neg hc.le,Real.mul_rpow (by norm_num) hh.le,inv_mul_eq_div,
    mul_comm ((402:ℝ)^ρ),← div_div]
  exact (div_eq_iff (by positivity : (402:ℝ)^ρ ≠ 0)).mpr (by rw [eq,mul_comm])

/-- A route using the local sign only, with the sign proved here from the given
spectral eigenfunction. No separate window estimate occurs in the premises. -/
theorem defectFromSpectral (pair : SharedZoomDriver P F K α γ μ X Y u v)
    (hm : μ ≠ 0) (q : Spectral K (scaling α γ) ρ Φ) :
    NonnegativeDefect P F Φ X Y (scaling α γ) ρ ∧
    Decay P F Φ X Y (scaling α γ) ρ := by
  have sign : NonnegativeDefect P F Φ X Y (scaling α γ) ρ := by
    intro h hh _ s hs x
    exact (actualDrop pair hm q hh hs x).2.1
  refine ⟨sign,?_⟩
  rcases pair with ⟨W,sx,sy,rfl,rfl⟩ | ⟨d,N,sx,sy,rfl,rfl⟩
  · exact whiteOfLocal hm sx sy q.meas q.weight sign
  · exact jumpOfLocal hm sx sy q.meas q.weight sign

end CriticalGeometry.L40

