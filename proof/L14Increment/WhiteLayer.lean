import L14Increment.Band
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set SheTheorem Unified Unified.Stable
open scoped Topology NNReal ENNReal
namespace SHEUnified.L14Increment
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {a : Stable.Index}
open SHEClosed.Actual SHEClosed.Actual.Driven
variable {k : ℕ} {γ α s M : ℝ} {T : ℝ≥0}
  {μ ν : FiniteMeasure ℝ}

namespace Band
variable (a : Stable.Index)

def startMark (r : ℝ) := (Stable.coefficient a / (a.val*r))^(a.val⁻¹)

theorem startMark_pos {r : ℝ} (hr : 0 < r) : 0 < startMark a r :=
  Real.rpow_pos_of_pos (div_pos (Stable.coefficient_pos a)
    (mul_pos (zero_lt_one.trans a.property.1) hr)) _

theorem startMark_rate {r : ℝ} (hr : 0 < r) : rate a (startMark a r) = r := by
  have ha := zero_lt_one.trans a.property.1
  have hc := Stable.coefficient_pos a
  rw [rate,startMark,Real.rpow_inv_rpow (by positivity) ha.ne']
  field_simp

theorem coord_band (hs : 0 < s) {d z : ℝ} (hd : 0 < d)
    (hz : z ∈ Icc s (lower a.val s d)) : fraction a.val s z ∈ Icc d 1 := by
  have ha := zero_lt_one.trans a.property.1
  have h := hs.trans_le hz.1
  refine ⟨?_,fraction_le ha hs hz.1⟩
  have h' := Real.rpow_le_rpow (div_nonneg hs.le (h.trans_le hz.2).le)
    (div_le_div_of_nonneg_left hs.le h hz.2) ha.le
  exact (fraction_lower ha hs hd).symm.trans_le h'

def whiteLo (k : ℕ) := startMark a (whiteRate k)
def whiteHi (k : ℕ) := lower a.val (whiteLo a k) (whiteScale k)

theorem lo_pos (hk : 1 < k) : 0 < whiteLo a k :=
  startMark_pos a (whiteRate_pos (by exact_mod_cast hk))

theorem lo_hi (hk : 1 < k) : whiteLo a k ≤ whiteHi a k :=
  le_mul_of_one_le_right (lo_pos a hk).le
    (tail_one (zero_lt_one.trans a.property.1) (d:=0) le_rfl
      ⟨whiteScale_pos (by exact_mod_cast hk),(whiteScale_lt (by exact_mod_cast hk)).le⟩)

def white (hk : 1 < k) : Band a k 2 where
  layer := {
    S := Icc (whiteLo a k) (whiteHi a k)
    measurable := measurableSet_Icc
    finite := by
      let : NullSingletonClass (marks a) := by unfold marks; infer_instance
      rw [← measure_congr Ioc_ae_eq_Icc,marks_interval a (lo_pos a hk) (lo_hi a hk)]
      exact ENNReal.ofReal_ne_top
    tag := whiteMark k ∘ fraction a.val (whiteLo a k)
    borel := by unfold whiteMark lower tail fraction; fun_prop
    limits := by
      have p : (1:ℝ) < k := by exact_mod_cast hk
      intro z hz
      have h := whiteMark_bounds p (coord_band a (lo_pos a hk) (whiteScale_pos p) hz)
      exact ⟨h.1,h.2.trans ((div_le_self zero_le_one p.le).trans p.le)⟩ }
  lo := whiteLo a k
  hi := whiteHi a k
  scale := whiteScale k
  pos := lo_pos a hk
  ord := lo_hi a hk
  nonneg := (whiteScale_pos (by exact_mod_cast hk)).le
  support := rfl
  tag _ _ := rfl

theorem white_law (hk : 1 < k) :
    let L := (white a hk).layer
    ((marks a).restrict L.S).map L.tag =
      (ENNReal.ofReal (whiteRate k) • quantiles (whiteScale k)).map (whiteMark k) := by
  have p : (1:ℝ) < k := by exact_mod_cast hk
  have m : Measurable (whiteMark k) := by unfold whiteMark lower tail; fun_prop
  have h := marks_quantiles a (lo_pos a hk) (lo_hi a hk)
  have eq : fraction a.val (whiteLo a k) (whiteHi a k) = whiteScale k :=
    fraction_lower (zero_lt_one.trans a.property.1) (lo_pos a hk) (whiteScale_pos p)
  have eq' : rate a (whiteLo a k) = whiteRate k := startMark_rate a (whiteRate_pos p)
  rw [eq,eq'] at h
  rw [← h,Measure.map_map m (meas_fraction ..)]
  rfl

theorem white_second (hk : 1 < k) :
    let L := (white a hk).layer
    (∫ z, (L.tag z)^2 ∂(marks a).restrict L.S) = 2 := by
  have h : Measurable (fun z : ℝ => z^2) := by fun_prop
  have m : Measurable (whiteMark k) := by unfold whiteMark lower tail; fun_prop
  have e := congrArg (fun ν : Measure ℝ => ∫ z, z^2 ∂ν) (white_law a hk)
  rw [integral_map (white a hk).layer.borel.aemeasurable h.aestronglyMeasurable,
    integral_map m.aemeasurable h.aestronglyMeasurable] at e
  exact e.trans (whiteVariance (by exact_mod_cast hk))

end Band

end SHEUnified.L14Increment
end
#print axioms SHEUnified.L14Increment.Band.white
#print axioms SHEUnified.L14Increment.Band.white_law
#print axioms SHEUnified.L14Increment.Band.white_second
