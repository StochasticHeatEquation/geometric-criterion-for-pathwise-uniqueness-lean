import Group12Main.SumKernel
import Group12Main.WeakSpectral

/- The critical branch needs no excess-coupling premise. A product of
   the unit-time laws gives the literal required ordered disagreement
   bound, including singular starts and the absorbing state. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal
namespace SHEUnified.Group12.Branching
open SHEUnified.Group12.Increment
open SHEUnified.Group12.Drift (occ_meas translated_heat)
variable {K : Law} {α γ b t s : ℝ} {ν δ : FM}

theorem product_joint (actual : actualLaw.{0} K α γ)
    (hj : α * γ = 1) (ht : 0 < t) (hs : 0 < s) (et : 1-b = t) (es : t*s = b)
    (ν δ : FM) :
    let k := powerIndex α γ
    ∃ p, orderedFullLaw K k b (ν+δ) ν p ∧
      ∀ R : ℝ, p.real (agree R)ᶜ =
        (K 1 (focus t k 0 δ)).real (Drift.occupied (Real.sqrt s * R)) := by
  let k := powerIndex α γ
  let J := rescaled K k t
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states actual).1
  let L := K 1 (focus t k 0 ν)
  let D := K 1 (focus t k 0 δ)
  let p := L.prod D
  have upper : Measurable addState ∧ p.map addState = J (1-s).toNNReal (ν+δ) := by
    refine ⟨measurable_addState,?_⟩
    change _ = K 1 (focus t k 0 (ν+δ))
    rw [focus_sum]
    exact actual_convolution actual hj 1 _ _
  have lower : Measurable (Prod.fst : FM × FM → FM) ∧ p.map Prod.fst = J (1-s).toNNReal ν :=
    ⟨measurable_fst,measurePreserving_fst.map_eq⟩
  obtain ⟨q,⟨pr,mx,mu,ord⟩,eq⟩ := ordered_push_joint (K := J) (s := s) hs k upper lower
    (Z := Prod.snd) (.of_forall fun _ => rfl)
  have law := restore_law (actual_scaling actual) ht hs et es
  refine ⟨q,⟨pr,mx.trans (law _),mu.trans (law _),ord⟩,fun R => ?_⟩
  rw [eq R]
  have ms : p.map Prod.snd = D := measurePreserving_snd.map_eq
  change p.real (Prod.snd ⁻¹' Drift.occupied (Real.sqrt s * R)) = D.real _
  rw [← map_measureReal_apply measurable_snd (occ_meas _),ms]

theorem local_critical (actual : actualLaw.{0} K α γ)
    (hj : α * γ = 1) (hb : b ∈ Ioo (0:ℝ) 1) :
    localSurvival K (powerIndex α γ) b := by
  letI : ∀ t, IsMarkovKernel (K t) := atStart.markov (actual_states actual).1
  let t := 1-b
  let s := b/t
  let k := powerIndex α γ
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  have hs : 0 < s := div_pos hb.1 ht.1
  have es : t*s = b := mul_div_cancel₀ b ht.1.ne'
  intro R _
  obtain ⟨D,S,pd,ps,z⟩ := Theory03.power_unit_survival actual
  obtain ⟨B,pb,bill⟩ := bill_cover (by linarith : 0 ≤ S) pd.le (Real.sqrt s*R)
  obtain ⟨C,pc,heat⟩ := translated_heat ht k 0
  refine ⟨B*C,mul_nonneg pb pc,?_⟩
  intro μ ν le _
  let δ := variation μ ν
  have sum : ν+δ = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  obtain ⟨p,hp,eq⟩ := product_joint actual hj ht.1 hs rfl es ν δ
  rw [sum] at hp
  refine ⟨p,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2,?_⟩
  rw [eq R,mul_assoc]
  exact (bill _ _ (z _)).trans (mul_le_mul_of_nonneg_left (heat δ) pb)

end SHEUnified.Group12.Branching

namespace SHEUnified.Group12
universe v

theorem critical_witness {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (hj : α * γ = 1) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  obtain ⟨K,ρ,H,G,hw⟩ := spectral_from_local_survival.{v} ha hg
    (fun _ a => Branching.local_critical a hj (by constructor <;> norm_num))
  exact ⟨K,ρ,H,G,hw,fun _ hb => ZoomBridge.Literal.paper_of_local hw.1 hb
    (Branching.local_critical hw.1 hj hb)⟩

theorem equality_witness {α : ℝ} (ha : 1 < α ∧ α ≤ 2) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α (1/α) K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α (1/α)) b := by
  have hp := zero_lt_one.trans ha.1
  exact critical_witness ha ⟨le_rfl,(div_lt_one hp).mpr ha.1⟩ (by field_simp)

theorem spectral_and_smoothing {α γ : ℝ} (ha : 1 < α ∧ α ≤ 2)
    (hg : 1/α ≤ γ ∧ γ < 1) (strict : 1/α < γ → Increment.GapCoupling α γ) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G ∧
      ∀ b ∈ Ioo (0:ℝ) 1, ZoomBridge.Literal.PaperSmoothing K (powerIndex α γ) b := by
  rcases hg.1.eq_or_lt with e|e
  · subst γ
    exact equality_witness ha
  · exact spectral_and_smoothing_from_gap ha hg (strict e)
end SHEUnified.Group12
end
#print axioms SHEUnified.Group12.Branching.product_joint
#print axioms SHEUnified.Group12.Branching.local_critical
#print axioms SHEUnified.Group12.equality_witness
#print axioms SHEUnified.Group12.spectral_and_smoothing
