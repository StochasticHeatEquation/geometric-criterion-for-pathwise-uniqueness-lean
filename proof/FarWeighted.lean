import FarLabel
open MeasureTheory Filter Set Group06.Disjoint
open scoped ENNReal NNReal
noncomputable section
namespace FarPair
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {q H a K C c h : ℝ}
variable (e f : Label P F q H a K C c h) {v : ℝ≥0}

def Label.b (z : Ω) := e.w z / h^a
def pairMean := ∫⁻ z, pos e.b z * pos f.b z * pos e.I z * pos f.I z ∂P
def massMean := ∫⁻ z, pos e.b z * pos f.w z * pos (e.M 2) z ∂P

theorem pair_cost (hh : 0 < h) (hc : 0 ≤ C)
    (ht : e.t ≤ f.t) (hv : v ∈ Icc f.t 2)
    (hp : ProductResult P F f.t v (e.X v) (f.X v))
    {A B : ℝ} (ha : 0 < A) (hb : 0 < B)
    (he : A ≤ c * (h + v - e.t)^H) (hf : B ≤ c * (h + (2:ℝ) - f.t)^H) :
    pairMean e f ≤ ENNReal.ofReal ((A*B)⁻¹*C) * massMean e f := by
  have hs := Real.rpow_pos_of_pos hh a
  have h2 : (2:ℝ≥0) ∈ Icc f.t 2 := ⟨f.time,le_rfl⟩
  have hev : v ∈ Icc e.t 2 := ⟨ht.trans hv.1,hv.2⟩
  have hscl (z : Ω) : pos f.b z * ENNReal.ofReal (h^a) = pos f.w z := by
    unfold pos Label.b
    rw [mul_comm, ← ENNReal.ofReal_mul hs.le, mul_div_cancel₀ _ hs.ne']
  have bm (d : Label P F q H a K C c h) : Measurable[F d.t] (pos d.b) :=
    (d.wm.div_const _).ennreal_ofReal
  have hz : Measurable (pos (f.X 2 2)) :=
    ((f.xm 2 h2 2 h2).mono (F.le 2) le_rfl).ennreal_ofReal
  have hd : Measurable (pos (e.M 2)) :=
    (((e.mart.1 ⟨2,e.time,le_rfl⟩).measurable).mono (F.le 2) le_rfl).ennreal_ofReal
  have hbf := f.lower h2 (A:=B) (by simpa using hf)
  have hmain := weighted hv.1 hp (e.xm v hev v ⟨hev.1,le_rfl⟩)
    (f.xm v hv v ⟨hv.1,le_rfl⟩) ((bm e).mono (F.mono ht) le_rfl) (bm f)
    f.wm.ennreal_ofReal hscl hz hd ((e.xn v hev).mono fun z h => h v ⟨hev.1,le_rfl⟩)
    (e.lower hev he) hbf (f.last hv) (e.initial f hc ht hv)
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos (by positivity),
     ENNReal.ofReal_mul ha.le]
  exact unscale (by positivity) (by finiteness) ENNReal.ofReal_ne_top hmain

#print axioms pair_cost
end FarPair
