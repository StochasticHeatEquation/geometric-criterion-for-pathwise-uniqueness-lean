import Unified.Theory06.VagueWeights
import Mathlib.Topology.MetricSpace.Pseudo.Basic

noncomputable section
open MeasureTheory Filter Set Topology
namespace Unified.Theory06.Vague

abbrev NZ := {ν : State // ν ≠ 0}

theorem nz_inhabited : Nonempty NZ := by
  let ν : State := ⟨Measure.dirac 0, inferInstance⟩
  refine ⟨ν, fun h => ?_⟩
  have e := congrArg (fun μ : State => (μ : Measure ℝ) univ) h
  simp [ν] at e

def ratio (f : State → ℝ) (ν : NZ) := |f ν| / V ν
def normV (f : State → ℝ) := ⨆ ν, ratio f ν
def boundedV (f : State → ℝ) := BddAbove (range (ratio f))

/-- Finite norm includes boundedness of the defining real supremum. -/
def familyBound (F : ℕ → State → ℝ) (C : ℝ) :=
  ∀ n, F n 0 = 0 ∧ boundedV (F n) ∧ normV (F n) ≤ C

def outer (L ε : ℝ) (f : State → ℝ) :=
  ∀ ν : NZ, ¬box L ν → ratio f ν ≤ ε

def Tail (F : ℕ → State → ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, ∀ n, outer L ε (F n)

def OnLevels (F : ℕ → State → ℝ) (f : State → ℝ) :=
  ∀ L, TendstoUniformlyOn F f atTop (level L)

variable {F : ℕ → State → ℝ} {f g : State → ℝ} {C : ℝ}

theorem norm_bound (h : ∀ ν, ratio f ν ≤ C) : boundedV f ∧ normV f ≤ C := by
  let := nz_inhabited
  exact ⟨⟨C,forall_mem_range.mpr h⟩,ciSup_le h⟩

theorem ratio_le (h : boundedV f) (ν : NZ) : ratio f ν ≤ normV f :=
  le_ciSup h ν

theorem norm_nonneg (h : boundedV f) : 0 ≤ normV f := by
  obtain ⟨ν⟩ := nz_inhabited
  exact (div_nonneg (abs_nonneg _) (v_nonneg _)).trans (ratio_le h ν)

theorem major (z : f 0 = 0) (b : boundedV f) (h : normV f ≤ C) (ν : State) :
    |f ν| ≤ C * V ν := by
  by_cases e : ν = 0
  · simp [e,z,v_zero]
  exact (div_le_iff₀ (v_pos e)).mp ((ratio_le b ⟨ν,e⟩).trans h)

theorem Tail.subseq (h : Tail F) (φ : ℕ → ℕ) : Tail (F ∘ φ) :=
  fun ε he => (h ε he).mono fun _ a n => a (φ n)

theorem OnLevels.point (h : OnLevels F f) (ν : State) :
    Tendsto (fun n => F n ν) atTop (𝓝 (f ν)) :=
  (h (Y ν)).tendsto_at (show ν ∈ level (Y ν) from le_refl (Y ν))

theorem OnLevels.relative (h : OnLevels F f) (ν : NZ) :
    Tendsto (fun n => ratio (F n) ν) atTop (𝓝 (ratio f ν)) :=
  (h.point ν).abs.div_const _

theorem inherit_outer (h : OnLevels F f) {L ε : ℝ} (a : ∀ n, outer L ε (F n)) :
    outer L ε f := fun ν b =>
  le_of_tendsto (h.relative ν) (Eventually.of_forall fun n => a n ν b)

theorem inherit_tail (h : OnLevels F f) (a : Tail F) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, outer L ε f :=
  fun ε he => (a ε he).mono fun _ => inherit_outer h

theorem inherit_bound (h : OnLevels F f) (a : familyBound F C) :
    f 0 = 0 ∧ boundedV f ∧ normV f ≤ C := by
  refine ⟨tendsto_nhds_unique (h.point 0) ?_, norm_bound fun ν => ?_⟩
  · simp_rw [fun n => (a n).1]
    exact tendsto_const_nhds
  · exact le_of_tendsto (h.relative ν) (Eventually.of_forall fun n =>
      (ratio_le (a n).2.1 ν).trans (a n).2.2)

theorem ratio_sub (f g : State → ℝ) (ν : NZ) :
    ratio (f-g) ν ≤ ratio f ν + ratio g ν := by
  unfold ratio
  rw [← add_div]
  exact div_le_div_of_nonneg_right (abs_sub _ _) (v_nonneg _)

theorem bounded_sub (a : boundedV f) (b : boundedV g) : boundedV (f-g) :=
  (norm_bound (C := normV f + normV g) fun ν =>
    (ratio_sub f g ν).trans (add_le_add (ratio_le a ν) (ratio_le b ν))).1

theorem weighted_limit (h : OnLevels F f) (a : Tail F) (b : familyBound F C) :
    Tendsto (fun n => normV (F n - f)) atTop (𝓝 0) := by
  have bf := (inherit_bound h b).2.1
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨L,o,p⟩ := ((a (ε/4) (by positivity)).and (eventually_gt_atTop 0)).exists
  have fo := inherit_outer h o
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (h L) (ε/2*boxFloor L)
    (mul_pos (by positivity) (boxFloor_pos p))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (norm_nonneg (bounded_sub (b n).2.1 bf))]
  apply lt_of_le_of_lt _ (half_lt_self he)
  refine (norm_bound (f := F n - f) (C := ε/2) fun ν => ?_).2
  by_cases q : box L ν
  · have e := hn ν q.2
    rw [Real.dist_eq,abs_sub_comm] at e
    exact (div_le_iff₀ (v_pos ν.property)).mpr
      (e.le.trans (mul_le_mul_of_nonneg_left (box_lower p q) (by positivity)))
  · exact (ratio_sub (F n) f ν).trans
      ((add_le_add (o n ν q) (fo ν q)).trans (by linarith))

theorem inherit_unit (h : OnLevels F f) (a : Tail F) (b : familyBound F 1)
    (u : ∀ n, normV (F n) = 1) : normV f = 1 := by
  obtain ⟨_,bf,l⟩ := inherit_bound h b
  refine le_antisymm l ?_
  have p : Tendsto (fun n => normV (F n - f) + normV f) atTop (𝓝 (normV f)) := by
    simpa using (weighted_limit h a b).add_const (normV f)
  refine ge_of_tendsto p (Eventually.of_forall fun n => ?_)
  rw [← u n]
  refine (norm_bound fun ν => ?_).2
  have e := ratio_sub (F n-f) (-f) ν
  rw [sub_neg_eq_add,sub_add_cancel] at e
  have t : ratio (-f) ν = ratio f ν := by simp [ratio]
  rw [t] at e
  exact e.trans (add_le_add (ratio_le (bounded_sub (b n).2.1 bf) ν) (ratio_le bf ν))

end Unified.Theory06.Vague
