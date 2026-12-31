import L14Gap.Physical
import Group12Main.TerminalSpectral
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open scoped NNReal ENNReal BoundedContinuousFunction
open Unified.Local17 Unified.Local17.Physical
open SHEUnified.Group12 SHEUnified.Group12.Terminal SHEUnified.Group12.Increment
namespace SHEUnified.L14Gap
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
attribute [local instance] SHEUnified.Group12.Terminal.fm_metrizable
universe v
variable {i : Option Stable.Index} {α γ b k s t a d : ℝ} {μ ν : FM} {K : Law}
local notation "mom" => Unified.Local17.Physical.moment
set_option maxHeartbeats 180000


def variance (b : ℝ) := b/(1-b)*128

theorem tiny_price (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (bound : relativePrice K (variance b)) :
    tiny K (powerIndex α γ) b := by
  let t := 1-b
  let s := b/t
  let k := powerIndex α γ
  have ht : t ∈ Ioc (0:ℝ) 1 := ⟨sub_pos.mpr hb.2,sub_le_self _ hb.1.le⟩
  have hs : 0 < s := div_pos hb.1 ht.1
  have es : t*s = b := mul_div_cancel₀ b ht.1.ne'
  have ps : 0 < s^(-k) := Real.rpow_pos_of_pos hs _
  obtain ⟨C,pc,heat⟩ := Drift.translated_heat ht k 0
  intro η he
  let a := min (η^8) (η^8/(s^(-k)*(C+1)))
  have pa : 0 < a := by unfold a; positivity
  obtain ⟨r,hr,pick⟩ := bound a pa
  refine ⟨r/(C+1),by positivity,?_⟩
  intro μ ν le ne loc small
  let δ := variation μ ν
  have sum : ν+δ = μ := by
    apply Subtype.ext
    rw [add_comm]
    exact variation_add_of_order le
  have nd : δ ≠ 0 := fun e => ne (sum.symm.trans (by rw [e,add_zero]))
  let x := focus t k 0 ν
  let y := focus t k 0 δ
  have ny : y ≠ 0 := focus_nonzero ht.1 k nd
  have py : 0 < mom y 4 := moment_pos ⟨y,ny⟩ (by norm_num)
  have hi : ¬ (1 ≤ mom y 4 ∨ mom x 4 ≤ mom y 4 ^ (1/4:ℝ)) := loc.2.2
  push Not at hi
  have nx : x ≠ 0 := by
    intro h
    have h' := hi.2
    rw [h,Unified.Local17.Physical.moment_zero] at h'
    exact h'.not_ge (Real.rpow_nonneg py.le _)
  have hy : mom y 4 ≤ (C+1)*gap μ ν := (heat δ).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (gap_pos ne).le)
  have yr := hy.trans_lt ((lt_div_iff₀' (by positivity : 0 < C+1)).mp small)
  obtain ⟨p,pr,hx,hu,ordered,tail⟩ := pick x y nx ny hi.1 yr hi.2
  have ex : p.map Prod.fst = K 1 (focus t k 0 μ) := by
    rw [← sum,focus_sum]
    exact hx
  have scale : s^(-k) * (a * mom y 4) ≤ η^8 * gap μ ν := by
    have ha : a * (s^(-k)*(C+1)) ≤ η^8 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    calc
      _ ≤ s^(-k) * (a * ((C+1)*gap μ ν)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy pa.le) ps.le
      _ = a * (s^(-k)*(C+1)) * gap μ ν := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha (gap_pos ne).le
  exact push_tiny actual hb hs ht.1 rfl es le ne he (min_le_left ..) scale ex hu ordered tail

theorem smooth_price (actual : actualLaw.{0} K α γ)
    (hb : b ∈ Ioo (0:ℝ) 1) (bound : relativePrice K (variance b)) :
    Smoothing (transition K (powerIndex α γ) b) V (modulus Y cost (1/8)) := by
  have bi : b ∈ Ioc (0:ℝ) 1 := ⟨hb.1,hb.2.le⟩
  have t := tiny_price actual hb bound
  apply smoothing_of_hybrid bi (fun μ => ((actual_states actual).1 μ).heat b bi)
  rcases actual with ⟨hg,rfl,rfl,_⟩ | ⟨e,hg,rfl,rfl,_⟩
  · exact hybrid_of_tiny (i:=none) hg hb t
  exact hybrid_of_tiny (i:=some e) hg hb t

theorem spectrum_price (ha : 1 < α ∧ α ≤ 2) (hg : 1/α ≤ γ ∧ γ < 1)
    (strict : 1/α < γ → ∀ K, actualLaw.{0} K α γ → relativePrice K (128/1023)) :
    ∃ (K : Law) (ρ : ℝ) (H : FM → ℝ) (G : Measure ℝ → ℝ),
      PaperWitness.{v} α γ K ρ H G := by
  refine spectral_at_one_ratio ha hg (fun hs K a =>
    smooth_price (b:=1/1024) a (by constructor <;> norm_num) ?_)
  rw [show variance (1/1024) = 128/1023 by norm_num [variance]]
  exact strict hs K a

end SHEUnified.L14Gap
end
#print axioms SHEUnified.L14Gap.tiny_price
#print axioms SHEUnified.L14Gap.smooth_price
#print axioms SHEUnified.L14Gap.spectrum_price
