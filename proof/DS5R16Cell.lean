import DS5R16Swap

/-! Physical cell for every trial at every permitted scale. Positive
    probability of the chosen cut is not needed for either transport. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Unified Unified.Stable
open DS5.Config DS5.First Unified.Theory11.Insertion
open scoped NNReal ENNReal Classical
namespace DS5.Push
set_option maxHeartbeats 2300000
variable {a : Index} {W : Window a} {ν : Input} {p : Point}


open SHEUnified.PairFive.Repair (Trial)
open SHEUnified.PairFive.Restart (Swap)
open Group17.StableArray (futureArray)

def times (r : ℝ≥0) (h : ℝ) : Set ℝ≥0 :=
  NNReal.toReal ⁻¹' Icc ((r:ℝ)-h+h/4) ((r:ℝ)-h+h/2)
def spaces (x h : ℝ) := Icc (x-Real.sqrt h/4) (x+Real.sqrt h/4)

def cell (a : Index) (r : ℝ≥0) (x ε h : ℝ) (hh : 0 < h) : Window a where
  carrier := times r h ×ˢ (spaces x h ×ˢ bandAt ε (h ^ (3/(2*a.val))))
  measurable := (measurable_coe_nnreal_real measurableSet_Icc).prod
    (measurableSet_Icc.prod ((show Measurable (fun y : ℝ => y / h ^ (3/(2*a.val))) by
      fun_prop) measurableSet_Icc))
  finite := by
    let d := h ^ (3/(2*a.val))
    have hd : 0 < d := Real.rpow_pos_of_pos hh _
    have ht : (volume : Measure ℝ).comap NNReal.toReal (times r h) < ∞ := by
      unfold times
      refine (Measure.comap_apply_le _ _
        (NNReal.continuous_coe.measurable measurableSet_Icc).nullMeasurableSet).trans_lt ?_
      exact (measure_mono (image_preimage_subset _ _)).trans_lt measure_Icc_lt_top
    have hz : marks a (bandAt ε d) < ∞ := by
      have sub : bandAt ε d ⊆ Ioi (d/2) := by
        intro z m
        have le : 1 ≤ z/d := m.1
        have := (le_div_iff₀ hd).mp le
        exact show d/2 < z by linarith
      apply (measure_mono sub).trans_lt
      rw [marks_above a (by positivity)]
      exact ENNReal.ofReal_lt_top
    rw [intensity_rectangle]
    exact ENNReal.mul_ne_top ht.ne (ENNReal.mul_ne_top measure_Icc_lt_top.ne hz.ne)

def upper (a : Index) (r : ℝ≥0) (x ε h : ℝ) (he : 0 < ε) (hh : 0 < h) :=
  up (cell a r x ε h hh) (T:=times r h) (X:=spaces x h)
    (d:=h ^ (3/(2*a.val))) rfl he (Real.rpow_pos_of_pos hh _)

def lower (a : Index) (r : ℝ≥0) (x ε h : ℝ) (he : 0 < ε) (hh : 0 < h) :=
  down (cell a r x ε h hh) (T:=times r h) (X:=spaces x h)
    (d:=h ^ (3/(2*a.val))) rfl he (Real.rpow_pos_of_pos hh _)

variable {q H b K A h ε : ℝ} {p : Trial (probLaw a) (F a) q H b K A h}

theorem physical_pair (he : 0 < ε) (hh : 0 < h) (small : h ≤ 1/8)
    (inside : p.cut ⊆ (upper a p.t p.x ε h he hh).active) :
    let θ := (upper a p.t p.x ε h he hh).transform
    let η := (lower a p.t p.x ε h he hh).transform
    let D := image (lower a p.t p.x ε h he hh) p.cut
    Swap (probLaw a) (F a) p.t (futureArray (driver a) p.t) p.cut D θ η ∧
    MapsTo θ p.cut D ∧ DS5.Grid.TestDensity (probLaw a) p.cut θ 1 ∧
    (∀ᵐ z ∂(probLaw a).restrict p.cut, p.w (θ z) = p.w z) ∧
    (∀ᵐ z ∂(probLaw a).restrict p.cut, ∃ y y' : Point,
      y.2.2 ≤ (1+ε) * h ^ (3/(2*a.val)) ∧ y'.2.2 ≤ (1+ε) * h ^ (3/(2*a.val)) ∧
      (driver a).N (θ z) + Measure.dirac y = (driver a).N z + Measure.dirac y') := by
  let W := cell a p.t p.x ε h hh
  have box : W.carrier = times p.t h ×ˢ (spaces p.x h ×ˢ bandAt ε (h ^ (3/(2*a.val)))) := rfl
  have start : h.toNNReal ≤ p.t := by
    rw [Real.toNNReal_le_iff_le_coe]
    linarith [p.tx.1]
  have early (y : Point) (hy : y ∈ W.carrier) : p.t-h.toNNReal < y.1 := by
    apply NNReal.coe_lt_coe.mp
    rw [NNReal.coe_sub start,Real.coe_toNNReal h hh.le]
    have lo : (p.t:ℝ)-h+h/4 ≤ y.1 := hy.1.1
    linarith
  have before : ∃ t : ℝ≥0, t < p.t ∧ ∀ y ∈ W.carrier, y.1 ≤ t := by
    refine ⟨((p.t:ℝ)-h+h/2).toNNReal,?_,?_⟩
    · apply NNReal.coe_lt_coe.mp
      rw [Real.coe_toNNReal _ (by linarith [p.tx.1])]
      linarith
    intro y hy
    exact NNReal.coe_le_coe.mp (le_trans (show (y.1:ℝ) ≤ (p.t:ℝ)-h+h/2 from hy.1.2)
      (Real.le_coe_toNNReal _))
  obtain ⟨swap,go⟩ := stable_swap box he (Real.rpow_pos_of_pos hh _) before p.mc inside
  obtain ⟨⟨test,_,pay⟩,mark⟩ :=
    stable_row (p:=p) (n:=p) hh box he inside early (Filter.EventuallyEq.rfl)
  exact ⟨swap,go,test,pay,mark⟩

#print axioms cell
#print axioms physical_pair
end DS5.Push
