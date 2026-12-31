import L13Combined

noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal RealInnerProductSpace Topology OrderChain.Stability
namespace OrderChain.Innovations
open OrderChain.Rank (H act)
open OrderChain.Smooth (Frame)
open OrderChain.Discrete (Mesh)
open OrderChain.Propagation (Simple Criterion residual)
open OrderChain.Spatial (steps additions heat heat_contract)
open OrderChain.Refinement (Time Ito innovation fixed freeze single)
open Unified.LinearInputs16.Unique
set_option maxHeartbeats 750000
local instance : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
   {q : Mesh P} {R : Frame}
   {A A' : Unified.Theory10.Heat} {Q : Unified.LinearInputs16.Rows A}
   {Q' : Unified.LinearInputs16.Rows A'} {hd : KernelDom Q} {hd' : KernelDom Q'}
   {g f : Ω → ℝ → H} {X Y : ℝ≥0 → Ω → H} {b : ℝ≥0 → Ω → ℝ → ℝ}

 

/-- At strictly positive lags the heat operators have a common strong
    limit at each diagonal point. The limit can be a domain projection. -/
def Diagonal (hd : KernelDom Q) : Prop :=
  ∀ r : ℝ≥0, ∀ z : H, ∃ w : H, ∀ a t : ℕ → ℝ≥0, (∀ n, a n < t n) →
    Tendsto a atTop (𝓝 r) → Tendsto t atTop (𝓝 r) →
    Tendsto (fun n => heat hd (a n) (t n) z) atTop (𝓝 w)

structure Regular (q : Mesh P) (X : ℝ≥0 → Ω → H) where
  repr : ℝ≥0 → Refinement.Random P
  ae : ∀ r ∈ Icc 0 q.horizon.toNNReal, ⇑(repr r) =ᵐ[P] X r
  cont : ContinuousOn repr (Icc 0 q.horizon.toNNReal)

structure Approximation (q : Mesh P) (b : ℝ≥0 → Ω → ℝ → ℝ) : Prop where
  meas : ∀ r ω, Measurable (b r ω)
  bound : ∀ r ω y, |b r ω y| ≤ q.L
  conv : ∀ᵐ r ∂volume, r ∈ Ioc (0:ℝ) q.horizon → ∀ᵐ ω ∂P, ∀ᵐ y ∂volume,
    Tendsto (fun n => q.b ω n (index q n r) y) atTop (𝓝 (b r.toNNReal ω y))

lemma in_time (q : Mesh P) (n j : ℕ) : atNode q n j ∈ Icc 0 q.horizon.toNNReal :=
  ⟨bot_le,Real.toNNReal_mono (q.grid.mem n j).2⟩

lemma strict_end (p : Partition q) :
    ∀ᵐ r ∂volume, r ∈ Ioc (0:ℝ) q.horizon →
      ∀ n, r.toNNReal < atNode q n (index q n r+1) := by
  have ha : ∀ᵐ r ∂volume, ∀ n j, r ≠ q.time n j :=
    ae_all_iff.mpr fun n => ae_all_iff.mpr fun j => by simp [ae_iff]
  filter_upwards [ha] with r hr ht n
  apply NNReal.coe_lt_coe.mp
  rw [node,Real.coe_toNNReal _ ht.1.le]
  exact lt_of_le_of_ne (selected p n ht).2.2 (hr _ _)

lemma heat_limit (p : Partition q) (a : Diagonal hd)
    {r : ℝ} (hr : r ∈ Ioc 0 q.horizon) (ht : ∀ n, r.toNNReal < atNode q n (index q n r+1))
    (v : H) : Tendsto (fun n => ‖steps hd q n (index q n r) v -
      heat hd r.toNNReal (atNode q n (index q n r+1)) v‖) atTop (𝓝 0) := by
  obtain ⟨w,hw⟩ := a r.toNNReal v
  have hn := node_close p hr
  have hs (n) : atNode q n (index q n r) < atNode q n (index q n r+1) := by
    apply NNReal.coe_lt_coe.mp
    rw [node,node]
    exact (selected p n hr).2.1.trans_le (selected p n hr).2.2
  have he := ((hw _ _ hs hn.1 hn.2).sub (hw _ _ ht tendsto_const_nhds hn.2)).norm
  rw [sub_self,norm_zero] at he
  exact he

lemma step_meas (h : Simple F q) (R : Frame) (n j : ℕ) (hj : j < q.N n) (i : Fin R.width) :
    Measurable (fun w : Ω × ℝ => Grid.g R q.b w.1 n j i w.2) := by
  have hb : Measurable (fun w : Ω × ℝ => q.b w.1 n j w.2) :=
    (h.joint n j hj).mono (MeasurableSpace.prod_mono (F.le _) le_rfl) le_rfl
  exact (measurable_const.mul hb).mul ((R.meas i).comp measurable_snd)

lemma limits (h : Simple F q) (a : Approximation q b) (R : Frame) :
    ∃ C, 0 ≤ C ∧ (∀ ω n j i y, |Grid.g R q.b ω n j i y| ≤ C) ∧
      (∀ r i ω y, |exactG R b r i ω y| ≤ C) := by
  obtain ⟨M,hM,he⟩ := R.uniform
  have hL := q.nonneg
  refine ⟨Real.sqrt 2 * q.L * M,by positivity,?_,?_⟩
  · intro ω n j i y
    rw [Grid.g,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h.bound ω n j y) (Real.sqrt_nonneg _))
      (he i y) (abs_nonneg _) (by positivity)
  intro r i ω y
  rw [exactG,abs_mul,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (a.bound _ ω y) (Real.sqrt_nonneg _))
    (he i y) (abs_nonneg _) (by positivity)

end OrderChain.Innovations
#check OrderChain.Innovations.heat_limit
#print axioms OrderChain.Innovations.heat_limit
#print axioms OrderChain.Innovations.limits
