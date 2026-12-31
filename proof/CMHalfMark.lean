import CMStableLow
import CMFirstExists

/-! Actual half-probability split of a nonempty editing window. The
upper endpoint fixed by the involution has zero intensity. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

open Unified.Local17.Zoom.Jump (markUnit mark_unit_pos)
variable {h : ℝ≥0}

theorem point_image {B : Window a} {p : Point} {ν : Measure Point}
    (hp : first B p ν) {f : Point → Point} (mf : Measurable f) (hf : preserves B f) :
    first B (f p) (act B f ν) := by
  have hj : first B p (rest B ν + Measure.dirac p) := by
    rwa [← chosen_single B hp,split]
  rw [act_one B hp mf]
  exact (first_swap B hp.2.1 hf).mpr hj

theorem low_iff (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {ν : Measure Point} {p : Point} (hp : first (actualBand a s hh x hc) p ν) :
    ν ∈ beforeLow a s hh x hc ↔ rank a c (p.2.2 / markUnit a h) < 1/2 := by
  constructor
  · rintro ⟨q,hq,h⟩
    rwa [first_single _ hp hq]
  · exact fun h => ⟨p,hp,h⟩

theorem half_point (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {ν : Measure Point} {p : Point} (hp : first (actualBand a s hh x hc) p ν)
    (hne : p.2.2 ≠ markUnit a h * c) :
    physicalEdit a s hh x hc ν ∈ beforeLow a s hh x hc ↔ ν ∉ beforeLow a s hh x hc := by
  have hd := mark_unit_pos a hh
  have hz : p.2.2/markUnit a h ∈ Icc 1 c := hp.2.1.2.2
  have hlt : p.2.2/markUnit a h < c := lt_of_le_of_ne hz.2 (by
    intro e; exact hne (((div_eq_iff hd.ne').mp e).trans (mul_comm _ _)))
  have hr : rank a c (p.2.2/markUnit a h) < 1 :=
    ((rank_inc a hc) (show p.2.2/markUnit a h ∈ Ioi 0 from zero_lt_one.trans_le hz.1)
      (show c ∈ Ioi 0 from zero_lt_one.trans hc) hlt).trans_eq (rank_top a hc)
  have hr0 := (rank_in a hc hz).1
  have hp' := point_image hp (swapAt_law a s hh x hc).measurable (swapAt_preserves a s hh x hc)
  refine (low_iff s hh x hc hp').trans (Iff.trans ?_ (not_congr (low_iff s hh x hc hp)).symm)
  change rank a c ((markUnit a h * exchange a c (p.2.2 / markUnit a h)) / markUnit a h) < _ ↔ _
  rw [mul_div_cancel_left₀ _ hd.ne',exchange,rank_after a hc (turn_in (rank_in a hc hz)).2,
    turn,ite_eq_left hr]
  split_ifs <;> constructor <;> intro h <;> linarith

theorem endpoint_empty (d : ℝ) :
    ∀ᵐ ω ∂P, ∀ p : Point, D.N ω {p} = 1 → p.2.2 ≠ d := by
  let B := (univ : Set ℝ≥0) ×ˢ (univ : Set ℝ) ×ˢ ({d} : Set ℝ)
  have : NullSingletonClass (marks a) := by unfold marks; infer_instance
  have hb : intensity a B = 0 := by unfold B; rw [intensity_rectangle];simp
  filter_upwards [D.N_null_of_intensity_null
    (MeasurableSet.univ.prod (MeasurableSet.univ.prod (measurableSet_singleton d))) hb]
    with ω h p hp he
  exact one_ne_zero (hp.symm.trans (measure_mono_null
    (singleton_subset_iff.mpr (show p ∈ B from ⟨mem_univ _,mem_univ _,he⟩)) h))

theorem split_point (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    let U := physicalEdit a s hh x hc
    let B := actualBand a s hh x hc
    let J := (beforeLow a s hh x hc).indicator (fun _ => (1:ℝ))
    ∀ᵐ ω ∂P,
      J (D.N ω) + J (U (D.N ω)) + {ω | D.count B ω = 0}.indicator (fun _ => (1:ℝ)) ω = 1 := by
  intro U B J
  have hb : ∀ p ∈ B.carrier, 0 < p.1 :=
    fun p hp => (show 0 < s+h/4 by positivity).trans_le hp.1.1
  filter_upwards [first_exists B D hb, D.version B,endpoint_empty D (markUnit a h*c)] with ω he hv h0
  rw [hv,Nat.cast_ne_zero] at he
  by_cases hz : D.count B ω = 0
  · have hn : ¬ lead B (D.N ω) := mt he.mp (not_ne_iff.mpr hz)
    have hl : D.N ω ∉ beforeLow a s hh x hc := fun ⟨p,hp,_⟩ => hn ⟨p,hp⟩
    have hu : U (D.N ω) = D.N ω := act_none B hn _
    rw [hu]
    simp [J,hl,hz]
  obtain ⟨p,hp⟩ := he.mpr hz
  have hiff : U (D.N ω) ∈ beforeLow a s hh x hc ↔ D.N ω ∉ beforeLow a s hh x hc :=
    half_point s hh x hc hp (h0 p hp.2.2.2)
  by_cases hl : D.N ω ∈ beforeLow a s hh x hc <;> simp [J,hz,hiff,hl]

end DotCM.Gate
#check @DotCM.Gate.point_image
#print axioms DotCM.Gate.point_image
#check @DotCM.Gate.low_iff
#print axioms DotCM.Gate.low_iff
#check @DotCM.Gate.half_point
#print axioms DotCM.Gate.half_point
#check @DotCM.Gate.endpoint_empty
#print axioms DotCM.Gate.endpoint_empty
#check @DotCM.Gate.split_point
#print axioms DotCM.Gate.split_point
