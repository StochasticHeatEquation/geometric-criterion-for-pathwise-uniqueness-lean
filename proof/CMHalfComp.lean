import CMShotPair

/-! The compensator of a field that does not depend on the mark
is exactly halved by the low-rank restriction. The upper endpoint
fixed by the swap is excluded only on an intensity-null set. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical Unified.Theory09
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) {h s t : ℝ≥0} {B : Window a}
    {f : Ω × Point → ℝ}

open Unified.Local17.Zoom.Jump (markUnit)
variable {q R : ℝ} {x : ℝ}

open Unified.Local17.Zoom.Jump (mark_unit_pos)

theorem swap_low (a : Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {p : Point} (hp : p ∈ (actualBand a s hh x hc).carrier)
    (hne : p.2.2 ≠ markUnit a h*c) :
    rank a c ((swapAt a h c p).2.2/markUnit a h) < 1/2 ↔
      ¬ rank a c (p.2.2/markUnit a h) < 1/2 := by
  have hd := mark_unit_pos a hh
  have hz : p.2.2/markUnit a h ∈ Icc 1 c := hp.2.2
  have hlt : p.2.2/markUnit a h < c := lt_of_le_of_ne hz.2 (by
    intro e; exact hne (((div_eq_iff hd.ne').mp e).trans (mul_comm _ _)))
  have hr : rank a c (p.2.2/markUnit a h) < 1 :=
    ((rank_inc a hc) (show p.2.2/markUnit a h ∈ Ioi 0 from zero_lt_one.trans_le hz.1)
      (show c ∈ Ioi 0 from zero_lt_one.trans hc) hlt).trans_eq (rank_top a hc)
  have hr0 := (rank_in a hc hz).1
  change rank a c ((markUnit a h * exchange a c (p.2.2 / markUnit a h)) / markUnit a h) < _ ↔ _
  rw [mul_div_cancel_left₀ _ hd.ne',exchange,rank_after a hc (turn_in (rank_in a hc hz)).2,
    turn,ite_eq_left hr]
  split_ifs <;> constructor <;> intro h <;> linarith


theorem no_endpoint (a : Index) (d : ℝ) :
    ∀ᵐ p ∂intensity a, p.2.2 ≠ d := by
  let B := (univ : Set ℝ≥0) ×ˢ (univ : Set ℝ) ×ˢ ({d} : Set ℝ)
  have : NullSingletonClass (marks a) := by unfold marks; infer_instance
  have hb : intensity a B = 0 := by unfold B; rw [intensity_rectangle];simp
  rw [ae_iff]
  refine measure_mono_null ?_ hb
  intro p hp
  exact ⟨mem_univ _,mem_univ _,Classical.byContradiction hp⟩

def bandMean (B : Window a) (f : Ω × Point → ℝ) (ω : Ω) :=
  ∫ p in B.carrier, f (ω,p) ∂intensity a

theorem half_comp (a : Index) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hf : ∀ ω p, f (ω,swapAt a h c p) = f (ω,p)) (ω : Ω)
    (hi : Integrable (fun p => clip (a:=a) s hh x hc f (ω,p)) (intensity a)) :
    compensator a (clip (a:=a) s hh x hc f) ω = (1/2)*bandMean (actualBand a s hh x hc) f ω := by
  let E := actualBand a s hh x hc
  let ν := (intensity a).restrict E.carrier
  let g := fun p => clip (a:=a) s hh x hc f (ω,p)
  let T := swapAt a h c
  have hs : ∀ p, p ∉ E.carrier → g p = 0 := fun p h => ite_eq_right (fun e => h e.1)
  have mp : MeasurePreserving T ν ν := swapAt_law a s hh x hc
  have ig : Integrable g ν := hi.integrableOn
  have it : Integrable (g ∘ T) ν := by
    have i : Integrable g (ν.map T) := by rw [mp.map_eq]; exact ig
    exact i.comp_aemeasurable mp.measurable.aemeasurable
  have he : (∫ p, g (T p) ∂ν) = ∫ p, g p ∂ν := by
    have ma : AEStronglyMeasurable g (ν.map T) := by rw [mp.map_eq]; exact ig.aestronglyMeasurable
    exact (integral_map mp.measurable.aemeasurable ma).symm.trans (by rw [mp.map_eq])
  have hs₁ : ∀ᵐ p ∂ν, g p + g (T p) = f (ω,p) := by
    filter_upwards [ae_restrict_mem E.measurable,ae_restrict_of_ae (no_endpoint a (markUnit a h*c))]
      with p hp hn
    have hp' := (swapAt_preserves a s hh x hc p hp).1
    have ht := swap_low a s hh x hc hp hn
    by_cases hl : rank a c (p.2.2/markUnit a h) < 1/2
    · dsimp only [g,T,clip]
      rw [ite_eq_left ⟨hp,hl⟩,ite_eq_right (fun e => ht.mp e.2 hl),add_zero]
    · dsimp only [g,T,clip]
      rw [ite_eq_right (fun e => hl e.2),ite_eq_left ⟨hp',ht.mpr hl⟩,hf,zero_add]
  have e : (∫ p, g p + g (T p) ∂ν) = ∫ p, f (ω,p) ∂ν := integral_congr_ae hs₁
  have it' : Integrable (fun p => g (T p)) ν := it
  rw [integral_add ig it',he] at e
  change (∫ p, g p ∂intensity a) = 1/2 * (∫ p, f (ω,p) ∂ν)
  rw [inside_integral hs]
  change (∫ p, g p ∂ν) = _
  linarith only [e]

end DotCM.Gate
#check @DotCM.Gate.swap_low
#print axioms DotCM.Gate.swap_low
#check @DotCM.Gate.no_endpoint
#print axioms DotCM.Gate.no_endpoint
#check @DotCM.Gate.half_comp
#print axioms DotCM.Gate.half_comp
