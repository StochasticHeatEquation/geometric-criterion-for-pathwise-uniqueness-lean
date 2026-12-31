import CMShotTail

/-! A pair of pathwise estimates for the actual sampled density. -/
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

theorem shot_sample (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hf : ∀ p, 0 ≤ f p) (hq : 1 < q) (hR : 0 < R) :
    let G := clip (a:=a) s hh x hc f
    let B := actualBand a s hh x hc
    let Y := sample D s hh x hc f 0
    MarkedPredictable F G →
    Integrable G (P.prod (intensity a)) →
    Integrable (powerField G q) (P.prod (intensity a)) →
    ∀ᵐ ω ∂P,
      0 ≤ Y ω ∧ Y ω ≤ shot D G ω ∧ Y ω ^ q ≤ shot D (powerField G q) ω ∧
      shot D G ω ≤ Y ω + R*collision D B ω + R^(1-q)*shot D (powerField G q) ω := by
  intro G B Y hp ig iq
  have ht : cutOffAt (s+h/2) G := clip_after s hh x hc f
  have hq0 := zero_lt_one.trans hq
  have hqt : cutOffAt (s+h/2) (powerField G q) := by
    intro ω p ht'
    rw [powerField,ht ω p ht',Real.zero_rpow hq0.ne']
  have hpq : MarkedPredictable F (powerField G q) := Measurable.pow_const hp q
  have hg : ∀ v, 0 ≤ G v := clip_nonneg s hh x hc hf
  filter_upwards [shot_section D hp ig ht,shot_section D hpq iq hqt,
    D.version B,first_physical D s hh x hc] with ω i₁ i₂ hv hfirst
  have hs : ∀ p, p ∉ B.carrier → G (ω,p) = 0 :=
    fun p h => if_neg fun he => h he.1
  have hy : 0 ≤ Y ω := (sample_valid D s hh x hc hf ω).1
  have hu : 0 ≤ shot D G ω := integral_nonneg (fun p => hg _)
  have hq' : 0 ≤ shot D (powerField G q) ω :=
    integral_nonneg fun p => Real.rpow_nonneg (hg _) _
  refine ⟨hy,?_⟩
  by_cases h0 : D.count B ω = 0
  · have hz : Y ω = 0 := by
      by_cases he : D.N ω ∈ beforeLow a s hh x hc
      · obtain ⟨p,hp',_⟩ := he
        exact False.elim ((hfirst.mp ⟨p,hp',fun _ h => first_single B h hp'⟩) h0)
      exact if_neg he
    have h₁ : shot D G ω = 0 := by
      rw [shot,inside_integral hs,Measure.restrict_eq_zero.mpr (by rw [hv,h0,Nat.cast_zero]),
        integral_zero_measure]
    rw [hz,Real.zero_rpow hq0.ne',h₁]
    refine ⟨le_rfl,hq',?_⟩
    simp only [collision,h0,Nat.cast_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,
      zero_pow,sub_zero,mul_zero,add_zero,zero_add]
    exact mul_nonneg (by positivity) hq'
  obtain ⟨p,hp',_⟩ := hfirst.mpr h0
  have he : Y ω = G (ω,p) := sample_clip D s hh x hc f ω hp'
  have h₁ : Y ω ≤ shot D G ω := he.trans_le (integral_atom_le hp'.2.2.2 (fun z => hg _) i₁)
  have h₂ : Y ω ^ q ≤ shot D (powerField G q) ω := by
    rw [he]
    exact integral_atom_le hp'.2.2.2 (fun z => Real.rpow_nonneg (hg _) _) i₂
  refine ⟨h₁,h₂,?_⟩
  rcases eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr h0) with h1|h1
  · have e : shot D G ω = Y ω := by
      rw [shot,inside_integral hs,only_atom hp' (by rw [hv,← h1,Nat.cast_one]),integral_dirac,he]
    rw [e]
    simp only [collision,← h1,Nat.cast_one,one_pow,sub_self,mul_zero,add_zero]
    exact le_add_of_nonneg_right (mul_nonneg (by positivity) hq')
  · exact (shot_tail hv h1 hR hq hs (fun p => hg _) i₁ i₂).trans
      (add_le_add (le_add_of_nonneg_left hy) le_rfl)

end DotCM.Gate
#check @DotCM.Gate.shot_sample
#print axioms DotCM.Gate.shot_sample
