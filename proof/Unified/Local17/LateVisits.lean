import Unified.Local17.LateSeries

open MeasureTheory Set Filter SheTheorem ProbabilityTheory
open scoped ENNReal NNReal Topology
noncomputable section
namespace Unified.Local17.Physical


variable {Ω : Type*} [m : MeasurableSpace Ω] {p : Measure Ω} {F : Filtration ℕ m}
    {K : Law} {k b M C D r : ℝ} {S : Ω → Set ℝ} {X : ℝ → ℕ → Ω → FM}

theorem eventual_clear [IsProbabilityMeasure p]
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    (chain : ∀ n j, CenterChain p F (X (Cover11.center b n j)) (full K k b) (Cover11.start b n j))
    (hit : ∀ n j, CellBound p F (X (Cover11.center b n j)) n (Cover11.hit S (Cover11.window b n j)) D) :
    ∀ᵐ ω ∂p, ∀ᶠ n in atTop, ω ∉ lateBad b M S X n := by
  have hw := Cover11.weight_top_pos
  have hq := (Real.rpow_pos_of_pos hb.1 (3/2:ℝ)).le
  have hr' := (Real.sqrt_nonneg b).trans hr.1
  unfold lateBad
  refine late_bc hb hr (L:=D*C*(heatKernel 128 0 ^ (1/4:ℝ))) (by positivity) ?_
  intro n j
  refine (late_miss_bound hb law hm hd off hg (chain n j) (Nat.div_le_self n 2) (hit n j)).trans
    (ENNReal.ofReal_le_ofReal ?_)
  have he : lateV (Cover11.start b n j) ≤ heatKernel 128 0 ^ (1/4:ℝ) := Cover11.weights b n j
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  ring

theorem late_window_inside (hb : b ∈ Ioo (0:ℝ) 1) {x : ℝ} (hx : x ∈ Icc (-1:ℝ) 1)
    (i : ℕ) : Ioo (x - Cover11.width b i) (x + Cover11.width b i) ⊆ Ioo (-2) 2 := by
  have hi : Cover11.width b i ≤ 1 := by
    apply (Real.sqrt_le_iff).mpr
    exact ⟨zero_le_one,by simpa using (pow_le_one₀ hb.1.le hb.2.le (n:=i))⟩
  intro y hy
  exact ⟨by linarith [hx.1,hy.1],by linarith [hx.2,hy.2]⟩

/-- The center may belong to a later cover. Its radius is taken at the visit level. -/
def qualifies (b M : ℝ) (X : ℝ → ℕ → Ω → FM) (i : ℕ) (ω : Ω) : Prop :=
  ∃ n, ∃ j : Fin (Cover11.number b n), X (Cover11.center b n j) i ω ∈ lateBox M ∧
    Ioo (Cover11.center b n j - Cover11.width b i) (Cover11.center b n j + Cover11.width b i)
      ⊆ Ioo (-2) 2

theorem qualifies_meas (hb : b ∈ Ioo (0:ℝ) 1)
    (ha : ∀ n j i, Measurable[F i] (X (Cover11.center b n j) i)) (i : ℕ) :
    MeasurableSet[F i] {ω | qualifies b M X i ω} := by
  have he : {ω | qualifies b M X i ω} =
      ⋃ n, ⋃ j, X (Cover11.center b n j) i ⁻¹' lateBox M := by
    ext ω
    simp only [mem_ofPred_eq,qualifies,mem_iUnion,mem_preimage]
    exact ⟨fun ⟨n,j,h,_⟩ => ⟨n,j,h⟩,fun ⟨n,j,h⟩ =>
      ⟨n,j,h,late_window_inside hb (Cover11.center_mem hb.1 n j) i⟩⟩
  rw [he]
  exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun j => ha n j i (lateBox_meas M)

theorem late_cells [IsProbabilityMeasure p]
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    (chain : ∀ n j, CenterChain p F (X (Cover11.center b n j)) (full K k b) (Cover11.start b n j))
    (hit : ∀ n j, CellBound p F (X (Cover11.center b n j)) n (Cover11.hit S (Cover11.window b n j)) D) :
    ∀ᵐ ω ∂p, ∀ᶠ n in atTop, ∀ j, ω ∈ Cover11.hit S (Cover11.window b n j) →
      ∃ i ∈ Ico (n-n/2) n, X (Cover11.center b n j) i ω ∈ lateBox M := by
  filter_upwards [eventual_clear hb law hm hc hd hr off hg chain hit] with ω hw
  filter_upwards [hw] with n hn
  intro j hj
  by_contra h
  apply hn
  refine mem_iUnion.mpr ⟨j,?_,hj⟩
  intro i hi
  rw [Nat.sub_add_cancel (Nat.div_le_self n 2)] at hi
  exact fun h' => h ⟨i,hi,h'⟩

theorem late_visits [IsProbabilityMeasure p]
    (hb : b ∈ Ioo (0:ℝ) 1) (law : ∀ μ, heatRead K b μ)
    (hm : 0 < M) (hc : 0 ≤ C) (hd : 0 ≤ D) (hr : r ∈ Icc (Real.sqrt b) 1)
    (off : ∀ μ ∉ box Y Z M, act (transition K k b) V μ ≤ b ^ (3/2:ℝ) * V μ)
    (hg : ∀ n : ℕ, ∀ μ, (act (transition K k b))^[n] V μ ≤ C * r^n * V μ)
    (chain : ∀ n j, CenterChain p F (X (Cover11.center b n j)) (full K k b) (Cover11.start b n j))
    (hit : ∀ n j, CellBound p F (X (Cover11.center b n j)) n (Cover11.hit S (Cover11.window b n j)) D) :
    ∀ᵐ ω ∂p, ω ∈ Cover11.hit S (Icc (-1) 1) → ∃ᶠ i in atTop, qualifies b M X i ω := by
  filter_upwards [late_cells hb law hm hc hd hr off hg chain hit] with ω hw
  intro hω
  refine frequently_atTop.mpr ?_
  intro N
  obtain ⟨n,hn,he⟩ := ((eventually_ge_atTop (2*N)).and hw).exists
  obtain ⟨j,hj⟩ := mem_iUnion.mp (Cover11.cover hb.1 S n hω)
  obtain ⟨i,⟨hlo,hhi⟩,hi⟩ := he j hj
  exact ⟨i,by omega,n,j,hi,late_window_inside hb (Cover11.center_mem hb.1 n j) i⟩

end Unified.Local17.Physical

#check Unified.Local17.Physical.eventual_clear
#print axioms Unified.Local17.Physical.eventual_clear
#check Unified.Local17.Physical.late_window_inside
#print axioms Unified.Local17.Physical.late_window_inside
#check Unified.Local17.Physical.qualifies
#print axioms Unified.Local17.Physical.qualifies
#check Unified.Local17.Physical.qualifies_meas
#print axioms Unified.Local17.Physical.qualifies_meas
#check Unified.Local17.Physical.late_cells
#print axioms Unified.Local17.Physical.late_cells
#check Unified.Local17.Physical.late_visits
#print axioms Unified.Local17.Physical.late_visits
