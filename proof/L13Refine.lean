import L13Criterion

/- Elementary Itô integrals on arbitrary deterministic refinements. The
   partition is allowed to repeat nodes. Time integrals use (s,t]. -/
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Refinement
open OrderChain.Rank (H)
open OrderChain.Smooth (Frame)
open OrderChain.Coordinate (inc term past_inner finite_isometry)
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
   {R : Frame} {s t : ℝ≥0}

abbrev Random (P : Measure Ω) := Lp H 2 P

structure Sample (R : Frame) (P : Measure Ω) (F : Filtration ℝ≥0 m) (s t : ℝ≥0) where
  N : ℕ
  time : ℕ → ℝ≥0
  mono : Monotone time
  first : time 0 = s
  last : time N = t
  b : ℕ → Fin R.width → Ω → H
  adapted : ∀ j i, Measurable[F (time j)] (b j i)
  mem : ∀ j i, MemLp (b j i) 2 P

variable (d : Sample R P F s t) (W : SheTheorem.WhiteNoise P F)

omit [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous] in
lemma step (j : ℕ) : d.time j ≤ d.time (j+1) := d.mono (Nat.le_succ j)

def component (j : ℕ) (i : Fin R.width) : Random P :=
  term R W i (step d j) (d.b j i) (d.adapted j i) (d.mem j i)

def update (j : ℕ) : Random P := ∑ i, component d W j i

def value : Random P := ∑ j ∈ Finset.range d.N, update d W j

lemma orthogonal {u : ℝ≥0} {x : Ω → H} (hx : Measurable[F u] x) (hm : MemLp x 2 P)
    (j : ℕ) (hj : u ≤ d.time j) :
    ⟪hm.toLp _, update d W j⟫ = 0 := by
  rw [update,inner_sum]
  exact Finset.sum_eq_zero fun i _ => past_inner R W i (step d j)
    (hx.mono (F.mono hj) le_rfl) hm (d.adapted j i) (d.mem j i)

lemma centered {x : Ω → H} (hx : Measurable[F s] x) (hm : MemLp x 2 P) :
    ⟪hm.toLp _,value d W⟫ = 0 := by
  rw [value,inner_sum]
  apply Finset.sum_eq_zero
  intro j _
  exact orthogonal d W hx hm j (d.first.ge.trans (d.mono (Nat.zero_le j)))

lemma orthogonal_step {j k : ℕ} (hj : j < k) : ⟪update d W j,update d W k⟫ = 0 := by
  rw [update,sum_inner]
  apply Finset.sum_eq_zero
  intro i _
  have hi := Propagation.right (R:=R) W (step d j) i
  have h₁ := (d.adapted j i).mono (F.mono (step d j)) le_rfl
  have h₂ : Measurable[F (d.time (j+1))]
      (fun ω => inc R W i (d.time j) (d.time (j+1)) ω • d.b j i ω) := by
    let : MeasurableSpace Ω := F (d.time (j+1))
    exact hi.smul h₁
  exact orthogonal d W h₂
    (Coordinate.adapted_mem R W i (step d j) (d.adapted j i) (d.mem j i)) k (d.mono hj)

def energy : ℝ :=
  ∑ j ∈ Finset.range d.N, ((d.time (j+1):ℝ)-d.time j) *
    ∑ i, ‖(d.mem j i).toLp _‖ ^ 2

theorem isometry : ‖value d W‖ ^ 2 = energy d := by
  rw [← real_inner_self_eq_norm_sq,value,sum_inner]
  apply Finset.sum_congr rfl
  intro j hj
  rw [inner_sum,Finset.sum_eq_single j]
  · rw [real_inner_self_eq_norm_sq]
    exact finite_isometry R W (step d j) (d.adapted j) (d.mem j)
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h|h
    · rw [real_inner_comm]
      exact orthogonal_step d W h
    exact orthogonal_step d W h
  · exact fun hj' => (hj' hj).elim

theorem read : ⇑(value d W) =ᵐ[P] fun ω => ∑ j ∈ Finset.range d.N,
    ∑ i, inc R W i (d.time j) (d.time (j+1)) ω • d.b j i ω := by
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  filter_upwards [ae_all_iff.mpr fun j => Lp.coeFn_fun_finsetSum Finset.univ (component d W j),
    ae_all_iff.mpr fun j => ae_all_iff.mpr fun i =>
      Coordinate.term_ae R W i (step d j) (d.adapted j i) (d.mem j i)] with ω hw hi
  apply Finset.sum_congr rfl
  intro j _
  erw [hw j]
  exact Finset.sum_congr rfl fun i _ => hi j i

end OrderChain.Refinement
#check OrderChain.Refinement.isometry
#print axioms OrderChain.Refinement.centered
#print axioms OrderChain.Refinement.isometry
#print axioms OrderChain.Refinement.read
