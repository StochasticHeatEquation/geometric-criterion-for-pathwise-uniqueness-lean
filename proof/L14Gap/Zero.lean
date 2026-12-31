import L14Gap.Interior
import Group12Main.FromLocal
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified
open scoped Topology NNReal ENNReal
open Unified.Local17 Unified.Local17.Physical Unified.Local18
open SHEUnified.Group12 SHEUnified.Group12.Increment SHEUnified.ZoomBridge
open SHEUnified.Group12.Drift (occ_meas translated_heat)
namespace SHEUnified.L14Gap
variable {i : Option Stable.Index} {γ L b : ℝ} {ν δ : FM}

local notation "mom" => Unified.Local17.Physical.moment


variable {K : Law} {α k : ℝ}

def zeroGate (K : Law) (k b : ℝ) :=
    ∀ η : ℝ, 0 < η → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : State, orderedStep K k b η C μ.val 0

theorem zero_local (hg : 1 / orderedAlpha i ≤ γ ∧ γ < 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    let k := powerIndex (orderedAlpha i) γ
    ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : State,
    ∃ p, orderedFullLaw (orderedKernel.{0} i hg) k b μ.val 0 p ∧
      p.real (agree R)ᶜ ≤ C * gap μ.val 0 := by
  dsimp only
  let t := 1-b
  let s := b/t
  let k := powerIndex (orderedAlpha i) γ
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  have hs : 0 < s := div_pos hb.1 ht.1
  have es : t*s = b := mul_div_cancel₀ b ht.1.ne'
  intro R _
  obtain ⟨B,pb,choose⟩ := unit_automatic hg (Real.sqrt s*R)
  obtain ⟨C,pc,heat⟩ := translated_heat ht k 0
  refine ⟨B*C,mul_nonneg pb pc,?_⟩
  intro x
  let μ := x.val
  let ν : FM := 0
  have le : ν.toMeasure ≤ μ.toMeasure := fun _ => zero_le
  have ne : μ ≠ ν := x.property
  let δ := variation μ ν
  have sum : ν+δ = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  have nd : δ ≠ 0 := fun e => ne (sum.symm.trans (by rw [e,add_zero]))
  let w := Theory09.ordered_power_weak_family hg (focus t k 0 ν) (focus t k 0 δ)
    (focus_nonzero ht.1 k nd)
  have occup := choose (focus t k 0 ν) (focus t k 0 δ) (focus_nonzero ht.1 k nd)
    (Or.inr (by rw [show ν = 0 from rfl,focus_zero,Unified.Local17.Physical.moment_zero]
                exact tail_nonneg _ _)) w
  obtain ⟨p,hp,eq⟩ := pair_joint (ν := ν) (b := b) hg nd ht.1 hs rfl es w
  rw [sum] at hp
  refine ⟨p,hp,?_⟩
  rw [eq R,mul_assoc]
  exact occup.trans (mul_le_mul_of_nonneg_left (heat δ) pb)

theorem actual_zero_gate (actual : actualLaw.{0} K α γ) (hb : b ∈ Ioo (0:ℝ) 1) :
    zeroGate K (powerIndex α γ) b := by
  have surv : ∀ R : ℝ, 0 < R → ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : State,
      ∃ p, orderedFullLaw K (powerIndex α γ) b μ.val 0 p ∧
        p.real (agree R)ᶜ ≤ C * gap μ.val 0 := by
    rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨e,hg,rfl,rfl,_⟩
    · exact zero_local (i:=none) hg hb
    exact zero_local (i:=some e) hg hb
  let k := powerIndex α γ
  intro η ep
  let B := b ^ (-k)
  have bp : 0 < B := Real.rpow_pos_of_pos hb.1 _
  let δ := η^8/B
  have dp : 0 < δ := by unfold δ; positivity
  have pn : (0:ℝ) < 128 := by norm_num
  have hd := pn.trans (outerWidth_gt hb)
  obtain ⟨R,hr,out⟩ := narrow_outside pn (outerWidth_gt hb) dp
  obtain ⟨C,hc,cp⟩ := surv R hr
  refine ⟨C,hc,?_⟩
  intro x
  let μ := x.val
  let ν : FM := 0
  have pair : ν.toMeasure ≤ μ.toMeasure := fun _ => zero_le
  obtain ⟨p,⟨pr,u,w,ord⟩,bad⟩ := cp x
  refine ⟨p,pr,u,w,ord,agree R,agree_meas R,?_,bad⟩
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have heat := fun ξ => ((actual_states actual).1 ξ).heat b bi
  have i := (distance_mean bi (heat μ) (heat ν) measurable_fst measurable_snd u w pair ord).1
  obtain ⟨j,bound⟩ := pulled_difference actual hb u w pair ord
  let d := fun z : FM × FM => Unified.Local17.Physical.moment (variation z.1 z.2) (outerWidth b)
  have s : (∫ z in agree R, gap z.1 z.2 ∂p) ≤ ∫ z in agree R, δ * d z ∂p := by
    refine integral_mono_ae i.integrableOn (j.const_mul δ).integrableOn ?_
    filter_upwards [ae_restrict_of_ae ord,ae_restrict_mem (agree_meas R)] with z h e
    exact ordered_exterior pn hd h e out
  have t : (∫ z in agree R, d z ∂p) ≤ B * gap μ ν :=
    (setIntegral_le_integral j (ae_of_all _ fun _ => tail_nonneg _ _)).trans_eq bound
  rw [integral_const_mul] at s
  refine s.trans ((mul_le_mul_of_nonneg_left t dp.le).trans_eq ?_)
  rw [← mul_assoc,show δ*B = η^8 from div_mul_cancel₀ _ bp.ne']


end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.actual_zero_gate
