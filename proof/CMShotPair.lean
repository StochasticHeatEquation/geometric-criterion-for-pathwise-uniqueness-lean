import CMShotSample

/-! Replace the two moments at a random selected point by ordinary
space-time intensity averages. Include the whole multiple-point
cost and do not condition the solution on a particular point. -/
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

open DotCM.Mix (cond_sum)

theorem shot_pair (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p) (hq : 1 < q) (hR : 0 < R)
    {m₀ M₀ : ℝ} (hsmall : R*(massUnit a c/8)^2 + R^(1-q)*M₀ ≤ m₀/2)
    {E : Set Ω} :
    let G := clip (a:=a) s hh x hc f
    let Y := sample D s hh x hc f 0
    MarkedPredictable F G →
    Integrable G (P.prod (intensity a)) →
    Integrable (powerField G q) (P.prod (intensity a)) →
    (∀ᵐ ω ∂P, ω ∈ E → m₀ ≤ P[compensator a G | F s] ω ∧
      P[compensator a (powerField G q) | F s] ω ≤ M₀) →
    Integrable Y P ∧ Integrable (fun ω => Y ω^q) P ∧
    ∀ᵐ ω ∂P, ω ∈ E →
      m₀/2 ≤ P[Y | F s] ω ∧ P[fun z => Y z^q | F s] ω ≤ M₀ := by
  intro G Y hp ig iq he
  let B := actualBand a s hh x hc
  let J := powerField G q
  let U := shot D G
  let V := shot D J
  let H := collision D B
  have hq0 := zero_lt_one.trans hq
  have ht : cutOffAt (s+h/2) G := clip_after s hh x hc f
  have hs : ∀ ω (p : Point), p.1 ≤ s → G (ω,p) = 0 := clip_before s hh x hc f
  have hs' : ∀ ω (p : Point), p.1 ≤ s → J (ω,p) = 0 := by
    intro ω p h; dsimp only [J,powerField]; rw [hs ω p h,Real.zero_rpow hq0.ne']
  have ht' : cutOffAt (s+h/2) J := by
    intro ω p h; dsimp only [J,powerField]; rw [ht ω p h,Real.zero_rpow hq0.ne']
  have hp' : MarkedPredictable F J := Measurable.pow_const hp q
  have iu : Integrable U P := (shot_mean D hp ig ht).1
  have iv : Integrable V P := (shot_mean D hp' iq ht').1
  have ih : Integrable H P := (collide_int D B).1
  have my : Measurable Y := sample_meas D s hh x hc mf 0
  have ep := shot_sample D s hh x hc hf hq hR hp ig iq
  have iy : Integrable Y P := by
    refine iu.mono' my.aestronglyMeasurable ?_
    filter_upwards [ep] with ω hw
    rw [Real.norm_of_nonneg hw.1]
    exact hw.2.1
  have iyq : Integrable (fun z => Y z^q) P := by
    refine iv.mono' (my.pow_const q).aestronglyMeasurable ?_
    filter_upwards [ep] with ω hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hw.1 q)]
    exact hw.2.2.1
  have i1 : Integrable (Y + R • H) P := iy.add (ih.const_mul _)
  have i2 : Integrable (Y + R • H + R^(1-q) • V) P := i1.add (iv.const_mul _)
  have hu := condExp_mono (m:=F s) iyq iv (ep.mono fun _ e => e.2.2.1)
  have hl := condExp_mono (m:=F s) iu i2 (ep.mono fun _ e => e.2.2.2)
  have hb : ∀ p ∈ B.carrier, s < p.1 :=
    fun p e => lt_of_lt_of_le (lt_add_of_pos_right s (by positivity : 0 < h/4)) e.1.1
  have ec : P[H | F s] =ᵐ[P] fun _ => (massUnit a c / 8)^2 := by
    have e := collide_cond D hb
    unfold B at e
    rw [physical_rate a s hh x hc] at e
    exact e
  refine ⟨iy,iyq,?_⟩
  filter_upwards [he,hu,hl,ec,shot_cond D hp ig hs ht,shot_cond D hp' iq hs' ht',
    cond_sum (F:=F) s iy ih R,cond_sum (F:=F) s i1 iv (R^(1-q))] with
    ω hv up lo ec' ueq veq e1 e2 hw
  obtain ⟨m1,m2⟩ := hv hw
  have e : P[V | F s] ω ≤ M₀ := veq.trans_le m2
  refine ⟨?_,up.trans e⟩
  have h1 : m₀ ≤ P[U | F s] ω := m1.trans_eq ueq.symm
  rw [e2,e1,ec'] at lo
  linarith only [lo,h1,hsmall,mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ R^(1-q))]

end DotCM.Gate
#check @DotCM.Gate.shot_pair
#print axioms DotCM.Gate.shot_pair
