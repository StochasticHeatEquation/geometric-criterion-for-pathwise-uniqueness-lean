import FarLabel
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}
variable (e f : Label P F q H a K C c h) {v : ℝ≥0}

def dist := max |e.x - f.x| (Real.sqrt ((f.t:ℝ) - e.t))
def R := min 1 (dist e f)

theorem window (ht : e.t ≤ f.t) (hq : 2 < q) (hk : 0 < K)
    (hh : 0 < h) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1/2)
    (hc : 2*K*(3*δ)^(1/q) ≤ 1) (hr : 0 < R e f)
    (hmesh : h ≤ δ * (R e f)^q) :
    ∃ v ∈ Icc f.t 2, δ * (R e f)^q ≤ h + v - e.t ∧
      ∀ r ∈ Ioc f.t v, Disjoint (e.J r) (f.J r) := by
  have hq' : 0 < q := by linarith
  have r1 : R e f ≤ 1 := min_le_left _ _
  have rd : R e f ≤ dist e f := min_le_right _ _
  rcases split_scale (gap:=(f.t:ℝ)-e.t) (x:=e.x) (y:=f.x)
      hq.le hr r1 (show δ ≤ 1 by linarith) rd with g|⟨d,g⟩
  · exact ⟨f.t,⟨le_rfl,f.time⟩,by linarith, fun r hr => False.elim (hr.1.not_ge hr.2)⟩
  let v : ℝ≥0 := ⟨(f.t:ℝ) + δ * (R e f)^q, by positivity⟩
  have ve : (v:ℝ) = f.t + δ * (R e f)^q := by
    rfl
  have vf : f.t ≤ v := by
    change (f.t:ℝ) ≤ (v:ℝ)
    rw [ve]
    exact le_add_of_nonneg_right (by positivity)
  have vt : v ≤ 2 := by
    change (v:ℝ) ≤ ((2:ℝ≥0):ℝ)
    norm_num
    have p := Real.rpow_le_one hr.le r1 hq'.le
    linarith [mul_le_of_le_one_right hd.le p,f.tx.2.1]
  have et : (e.t:ℝ) ≤ f.t := ht
  refine ⟨v,⟨vf,vt⟩,by linarith,?_⟩
  intro r hrr
  have fr : (f.t:ℝ) ≤ r := hrr.1.le
  have rv : (r:ℝ) ≤ v := hrr.2
  have ux := radius hk.le hd hq' hr (show 0 ≤ h + r - e.t by linarith)
    (by linarith) hc
  have uy := radius hk.le hd hq' hr (show 0 ≤ h + r - f.t by linarith)
    (by linarith) hc
  refine Set.disjoint_left.mpr ?_
  intro z hz hz'
  have a1 := e.rad r ⟨ht.trans hrr.1.le,hrr.2.trans vt⟩ z hz
  have a2 := f.rad r ⟨hrr.1.le,hrr.2.trans vt⟩ z hz'
  rw [abs_sub_comm z e.x] at a1
  linarith [abs_sub_le e.x z f.x]

#print axioms window
end FarPair
