import CMFiniteCharge

/-! The selected pre-edit sample has an integrable q power by compensation.
This establishes the actual single-atom source moment before invoking any
difference equation. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal Topology
namespace DotCM.Gate
open Classical
variable {a : Index}
open Unified Unified.Local16 G23.JointLaw
open Unified.Local17.Zoom.Jump
open DS5.Moments (markBox timeBox spaceBox)
variable {s h : ℝ≥0} {x c : ℝ}

open DotCM.Mix (FiniteCharge finite_of_cost)
open Unified.Theory09
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
  {ξ γ q l H : ℝ} {f : Ω × Point → ℝ} {E : Set Ω}

theorem marked_ready (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    (hξ : 0 ≤ ξ) (hg : 0 < γ) (hg' : γ < 1) (hq : 1 < q)
    (mf : Measurable f) (hf : ∀ p, 0 ≤ f p)
    (hp : MarkedPredictable F (clip (a:=a) s hh x hc f))
    (hi : bandInput (actualBand a s hh x hc) P F s E f q l H) :
    FiniteCharge P (charge D s hh x hc ξ γ mf) q := by
  let Y := sample D s hh x hc f 0
  let G := clip (a:=a) s hh x hc f
  let J := powerField G q
  have hq0 := zero_lt_one.trans hq
  have ig := clip_int s hh x hc hi.1
  have iq : Integrable J (P.prod (intensity a)) := by
    have eq : J = clip (a:=a) s hh x hc (powerField f q) := by
      funext p
      dsimp only [J,G,clip,powerField]
      split <;> simp [Real.zero_rpow hq0.ne']
    rw [eq]
    exact clip_int s hh x hc hi.2.1
  have ht : cutOffAt (s+h/2) G := clip_after s hh x hc f
  have ht' : cutOffAt (s+h/2) J := by
    intro ω p h
    dsimp only [J,powerField]
    rw [ht ω p h,Real.zero_rpow hq0.ne']
  have hp' : MarkedPredictable F J := Measurable.pow_const hp q
  have iv := (shot_mean D hp' iq ht').1
  have ep := shot_sample D s hh x hc hf hq zero_lt_one hp ig iq
  have iy : Integrable (fun z => Y z^q) P := by
    refine iv.mono' ((sample_meas D s hh x hc mf 0).pow_const q).aestronglyMeasurable ?_
    filter_upwards [ep] with ω hw
    rw [Real.norm_of_nonneg (Real.rpow_nonneg hw.1 q)]
    exact hw.2.2.1
  have i := ((integrable_const (1:ℝ)).add iy).const_mul ((c-1)^q)
  refine finite_of_cost hq0.le ?_ i ?_
  · filter_upwards with ω
    dsimp only [charge,Kernel.coe_mk]
    rw [smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact ENNReal.ofReal_ne_top
  · filter_upwards with ω
    obtain ⟨hv,hz,hl⟩ := sample_valid D s hh x hc hf ω
    rw [charge_mass D s hh x hc hξ hg hg' mf hf ω]
    exact (cost_pair a hc hz hl hξ hg hg' hq zero_lt_one hv).2.2.1

end DotCM.Gate
#check @DotCM.Gate.marked_ready
#print axioms DotCM.Gate.marked_ready
