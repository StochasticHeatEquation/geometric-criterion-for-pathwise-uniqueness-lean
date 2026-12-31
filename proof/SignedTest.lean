import RecordEndpoint

noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal Matrix BoundedContinuousFunction
open Unified.Theory11 DotCM.Cells SHEUnified.R4 SHEClosed.Actual.Tight
namespace Unified.Theory12.DC30

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {W : WhiteNoise P F} {n : ℕ} {ξ γ : ℝ}

def DownRead (P : Measure Ω) (R A : Ω → ℝ) :=
  Integrable (fun ω => A ω * R ω) P ∧ (∫ ω, A ω * R ω ∂P) ≤ 0

variable {R A B : Ω → ℝ} {X : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem DownRead.add (a : DownRead P R A) (b : DownRead P R B) :
    DownRead P R (fun ω => A ω + B ω) := by
  simp only [DownRead,add_mul]
  exact ⟨a.1.add b.1,(integral_add a.1 b.1).trans_le (add_nonpos a.2 b.2)⟩

omit [IsProbabilityMeasure P] in
theorem DownRead.scale (a : DownRead P R A) {c : ℝ} (hc : 0 ≤ c) :
    DownRead P R (fun ω => c * A ω) := by
  simp only [DownRead,mul_assoc]
  rw [integral_const_mul]
  exact ⟨a.1.const_mul _,mul_nonpos_of_nonneg_of_nonpos hc a.2⟩

omit [IsProbabilityMeasure P] in
theorem DownRead.congr (a : DownRead P R A) (he : B =ᵐ[P] A) : DownRead P R B := by
  have e : (fun ω => B ω * R ω) =ᵐ[P] (fun ω => A ω * R ω) :=
    he.mono fun ω h => congrArg (· * R ω) h
  exact ⟨a.1.congr e.symm,(integral_congr_ae e).trans_le a.2⟩

omit [IsProbabilityMeasure P] in
theorem down_sum {ι : Type*} (s : Finset ι) {A : ι → Ω → ℝ} (h : ∀ j ∈ s, DownRead P R (A j)) :
    DownRead P R (fun ω => ∑ j ∈ s, A j ω) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [DownRead]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self ..)).add (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

omit [IsProbabilityMeasure P] in
theorem integral_pair (h : MemLp A 2 P) (g : MemLp R 2 P) :
    (∫ ω, A ω * R ω ∂P) = inner ℝ (h.toLp _) (g.toLp _) := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [h.coeFn_toLp,g.coeFn_toLp] with ω a b
  simp [a,b,mul_comm]

omit [IsProbabilityMeasure P] in
theorem down_limit (h : ∀ k, DownRead P R (X k)) (ha : MemLp A 2 P) (hr : MemLp R 2 P)
    (hi : ∀ k, MemLp (X k) 2 P) (hl : Tendsto (fun k => ∫ ω, (X k ω - A ω)^2 ∂P)
      atTop (𝓝 0)) : DownRead P R A := by
  have ht : Tendsto (fun k => (hi k).toLp _) atTop (𝓝 (ha.toLp _)) := by
    apply tendsto_sq_norm
    exact hl.congr fun k => sq_distance (hi k).coeFn_toLp.symm ha.coeFn_toLp.symm
  refine ⟨ha.integrable_mul hr,?_⟩
  rw [integral_pair ha hr]
  exact le_of_tendsto (ht.inner (tendsto_const_nhds (x := hr.toLp _)))
    (Eventually.of_forall fun k => (integral_pair (hi k) hr).symm.trans_le (h k).2)

variable {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0} {D : SpatialCell}

theorem mesh_down (hr : MemLp R 2 P) (h : MomentPath P t H) (hm : Adapted F H)
    (hb : Reads W A (band D t H))
    (hp : ∀ a b : ℝ≥0, a < b → b ≤ t → DownRead P R (stepPay W D H a b)) :
    DownRead P R A := by
  have hs (a b : ℝ≥0) (hab : a ≤ b) (ht : b ≤ t) :
      DownRead P R (stepPay W D H a b) := by
    rcases eq_or_lt_of_le hab with e|e
    · subst b
      have z : Reads W (stepPay W D H a a) (fun _ => 0) := by
        refine reads_congr (slice_reads W D le_rfl (hm a) (h.mem ht)) EventuallyEq.rfl ?_
        exact ae_of_all _ fun _ => by simp [slice]
      exact DownRead.congr (A := fun _ => 0) (by simp [DownRead]) (reads_unique z (reads_zero W))
    · exact hp a b e ht
  have m (k) := mesh_reads W D hm k t (fun _ hs => h.mem hs)
  have he := mesh_error h (fun k => reads_L2 (reads_sub (m k) hb))
  refine down_limit (X := fun k => meshPay W D H k t) ?_ (reads_second hb).1 hr
    (fun k => (reads_second (m k)).1) ?_
  · intro k
    have e := (mesh_bracket k t).1
    refine DownRead.add (down_sum _ ?_) (hs _ _ e le_rfl)
    intro j hj
    exact hs _ _ (mesh_mono k (Nat.le_succ j)) ((mesh_mono k (Finset.mem_range.mp hj)).trans e)
  · exact he.congr fun k => (reads_second (reads_sub (m k) hb)).2.symm

end Unified.Theory12.DC30
end
#check Unified.Theory12.DC30.down_limit
#print axioms Unified.Theory12.DC30.down_limit
#check Unified.Theory12.DC30.mesh_down
#print axioms Unified.Theory12.DC30.mesh_down
