import CMSourcePair

/-! The source location is normalized from the actual first edited
point. The arbitrary default (1/4,0) always has charge zero. -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)

open Unified.Local17.Zoom.Jump (markUnit)
variable {h : ℝ≥0}

open SHEUnified.Group11.Source (Z)

def cellTime (s h : ℝ≥0) (p : Point) : ℝ := ((p.1:ℝ)-s)/h

def cellPosition (h : ℝ≥0) (x : ℝ) (p : Point) : ℝ :=
  (p.2.1-x)/Real.sqrt h

def sourcePlace (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ω : Ω) : Z :=
  ((sample D s hh x hc (fun v => cellTime s h v.2) (1/4) ω).toNNReal,
   sample D s hh x hc (fun v => cellPosition h x v.2) 0 ω)

def central (z : Z) := z.1 ∈ Icc (1/4:ℝ≥0) (1/2) ∧ z.2 ∈ Icc (-1/4:ℝ) (1/4)

theorem place_meas (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    Measurable (sourcePlace D s hh x hc) := by
  have t := sample_meas D s hh x hc (f:=fun v => cellTime s h v.2)
    (by unfold cellTime; fun_prop) (1/4)
  have y := sample_meas D s hh x hc (f:=fun v => cellPosition h x v.2)
    (by unfold cellPosition; fun_prop) 0
  exact (measurable_real_toNNReal.comp t).prodMk y

theorem place_at (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ω : Ω) {p : Point}
    (hp : first (actualBand a s hh x hc) p (D.N ω))
    (hl : rank a c (p.2.2 / markUnit a h) < 1/2) :
    sourcePlace D s hh x hc ω = ((cellTime s h p).toNNReal,cellPosition h x p) := by
  rw [sourcePlace,sample_eq D s hh x hc _ _ ω hp hl,sample_eq D s hh x hc _ _ ω hp hl]

theorem place_in (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ω : Ω) :
    central (sourcePlace D s hh x hc ω) := by
  by_cases he : D.N ω ∈ beforeLow a s hh x hc
  · obtain ⟨p,hp,hl⟩ := he
    rw [place_at D s hh x hc ω hp hl]
    have ht : p.1 ∈ calendar s h := hp.2.1.1
    have hy : p.2.1 ∈ location h x := hp.2.1.2.1
    have h0 : 0 < (h:ℝ) := hh
    have hm := Real.sqrt_pos.mpr h0
    have h1 : (s:ℝ)+(h:ℝ)/4 ≤ (p.1:ℝ) := by exact_mod_cast ht.1
    have h2 : (p.1:ℝ) ≤ (s:ℝ)+(h:ℝ)/2 := by exact_mod_cast ht.2
    have ht1 : 1/4 ≤ cellTime s h p := (le_div_iff₀ h0).mpr (by linarith)
    have ht2 : cellTime s h p ≤ 1/2 := (div_le_iff₀ h0).mpr (by linarith)
    have ht0 : 0 ≤ cellTime s h p := by linarith
    refine ⟨?_,(le_div_iff₀ hm).mpr (by linarith [hy.1]),(div_le_iff₀ hm).mpr (by linarith [hy.2])⟩
    rw [mem_Icc,← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ ht0]
    norm_num
    exact ⟨ht1,ht2⟩
  · norm_num [central,sourcePlace,sample,he]
    rw [← NNReal.coe_le_coe,← NNReal.coe_le_coe,Real.coe_toNNReal _ (by norm_num)]
    norm_num

theorem central_box {z : Z} (hz : central z) : DotCM.Mix.sourceBox z := by
  have h : (1/2:ℝ≥0) ≤ 1 := by norm_num
  exact ⟨⟨lt_of_lt_of_le (by norm_num) hz.1.1,hz.1.2.trans h⟩,
    abs_le.mpr ⟨by linarith [hz.2.1],by linarith [hz.2.2]⟩⟩

end DotCM.Gate
#check @DotCM.Gate.place_meas
#print axioms DotCM.Gate.place_meas
#check @DotCM.Gate.place_at
#print axioms DotCM.Gate.place_at
#check @DotCM.Gate.place_in
#print axioms DotCM.Gate.place_in
#check @DotCM.Gate.central_box
#print axioms DotCM.Gate.central_box
