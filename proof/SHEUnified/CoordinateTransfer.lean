import Unified.Theory14.StoppedBridge

open MeasureTheory Filter Topology Set Unified.Theory14 Unified.Theory14.Dual
open scoped NNReal ENNReal

namespace SHEUnified

variable {Ω : Type} {D : Finset ℤ} {L : Model D} {T : ℝ≥0}
    {N : ℤ → Ω → Measure Raw} {τ : Ω → WithTop ℝ≥0}
    {X U V W : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω}

/-- All positive input atoms occur in the given time interval. In
particular the two descriptions use the same threshold at time T. -/
theorem horizon_arrivals (ok : legal L T (positive N) ω)
    (safe : (T : WithTop ℝ≥0) < τ ω)
    (pre : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, W (r,ω) i = U (r,ω) i) :
    arrivals L N (fun _ => ↑T) W ω = arrivals L N τ U ω := by
  ext a
  have main (hi : a.1 ∈ D) (hm : 1 ≤ N a.1 ω {a.2}) (ha : 0 < a.2.2.2) :
      a.2.1 ∈ Ioc 0 T := by
    have hp : (⟨a.1,hi⟩,a.2) ∈ points D (positive N) ω := by
      change 1 ≤ positive N a.1 ω {a.2}
      rwa [positive_atom N _ _ ha]
    exact (ok _ hp).1
  constructor
  · rintro ⟨hi,hm,ha,hq⟩
    have ht := main hi hm ha
    have hle := WithTop.coe_le_coe.mpr ht.2
    refine ⟨hi,hm,ha,?_⟩
    simpa only [ite_eq_left (And.intro ht.1 hle),ite_eq_left (And.intro ht.1 (hle.trans safe.le)),
      pre _ ht _ hi] using hq
  · rintro ⟨hi,hm,ha,hq⟩
    have ht := main hi hm ha
    have hle := WithTop.coe_le_coe.mpr ht.2
    refine ⟨hi,hm,ha,?_⟩
    simpa only [ite_eq_left (And.intro ht.1 hle),ite_eq_left (And.intro ht.1 (hle.trans safe.le)),
      pre _ ht _ hi] using hq

/-- Equality on the killed domain suffices for the drift, even when
a nearest neighbour is missing or the domain is disconnected. -/
theorem domain_drift_eq {v x : ℤ → ℝ} (eq : ∀ j ∈ D, v j = x j) {i : ℤ} (hi : i ∈ D) :
    rawDrift L v i = rawDrift L x i := by
  have left : (if i - 1 ∈ D then v (i - 1) else 0) =
      (if i - 1 ∈ D then x (i - 1) else 0) := by
    split
    · exact eq _ (by assumption)
    · rfl
  have right : (if i + 1 ∈ D then v (i + 1) else 0) =
      (if i + 1 ∈ D then x (i + 1) else 0) := by
    split
    · exact eq _ (by assumption)
    · rfl
  unfold rawDrift
  rw [left,right,eq i hi]

/-- The local coordinate law transfers without differentiating a limit.
At an interior observation time the two trajectories agree on a neighbourhood. -/
theorem horizon_coordinates (h : Coordinates L T N τ X U ω)
    (ok : legal L T (positive N) ω) (safe : (T : WithTop ℝ≥0) < τ ω)
    (post : ∀ r ≤ T, ∀ i ∈ D, V (r,ω) i = X (r,ω) i)
    (pre : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, W (r,ω) i = U (r,ω) i) :
    Coordinates L T N (fun _ => ↑T) V W ω := by
  have ar := horizon_arrivals ok safe pre
  constructor
  · intro r hr i hi
    apply (h.right r hr i hi).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with t ht
      exact post t (show t < T from ht).le i hi
    · exact post r hr.le i hi
  · intro r hr quiet i hi
    rw [ar] at quiet
    have inside (t : ℝ) (ht : t < T) : t.toNNReal ≤ T := by
      simpa using Real.toNNReal_le_toNNReal ht.le
    rw [domain_drift_eq (L := L) (post _ (inside r hr.2)) hi]
    apply (h.eqn r hr quiet i hi).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hr.2] with t ht
    exact post _ (inside t ht) i hi
  · rw [ar]
    intro a ha i hi
    have hp : (⟨a.1,ha.1⟩,a.2) ∈ points D (positive N) ω := by
      change 1 ≤ positive N a.1 ω {a.2}
      rw [positive_atom N _ _ ha.2.2.1]
      exact ha.2.1
    have ht : a.2.1 ∈ Ioc 0 T := (ok _ hp).1
    rw [post _ ht.2 i hi,pre _ ht i hi]
    exact h.jump a ha i hi

/-- The pre-state is the left limit on the full interval. -/
theorem horizon_left (safe : (T : WithTop ℝ≥0) < τ ω)
    (left : ∀ r : ℝ≥0, 0 < r → (r : WithTop ℝ≥0) ≤ τ ω → ∀ i ∈ D,
      Tendsto (fun t => X (t,ω) i) (𝓝[<] r) (𝓝 (U (r,ω) i)))
    (post : ∀ r ≤ T, ∀ i ∈ D, V (r,ω) i = X (r,ω) i)
    (pre : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, W (r,ω) i = U (r,ω) i) :
    ∀ r ∈ Ioc 0 T, ∀ i ∈ D, Tendsto (fun t => V (t,ω) i) (𝓝[<] r) (𝓝 (W (r,ω) i)) := by
  intro r hr i hi
  rw [pre _ hr i hi]
  apply (left r hr.1 ((WithTop.coe_le_coe.mpr hr.2).trans safe.le) i hi).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (post t ((show t < r from ht).le.trans hr.2) i hi).symm

/-- Zero exterior prevents spurious changes off the killed lattice. -/
theorem horizon_changes (safe : (T : WithTop ℝ≥0) < τ ω) (ch : changes L N τ X U ω)
    (post : ∀ r ≤ T, ∀ i ∈ D, V (r,ω) i = X (r,ω) i)
    (pre : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, W (r,ω) i = U (r,ω) i)
    (out : ∀ r, ∀ i ∉ D, V (r,ω) i = W (r,ω) i) :
    changes L N (fun _ => ↑T) V W ω := by
  intro r hne
  have ht : 0 < r ∧ (r : WithTop ℝ≥0) ≤ ↑T := by
    by_contra h
    exact hne (by simp only [active,ite_eq_right h])
  have hr : r ∈ Ioc 0 T := ⟨ht.1,WithTop.coe_le_coe.mp ht.2⟩
  have hs := And.intro ht.1 (ht.2.trans safe.le)
  have old : active τ X (r,ω) ≠ active τ U (r,ω) := by
    intro he
    apply hne
    simp only [active,ite_eq_left ht,ite_eq_left hs] at he ⊢
    funext i
    by_cases hi : i ∈ D
    · rw [post r hr.2 i hi,pre r hr i hi,he]
    · exact out r i hi
  obtain ⟨i,hi,p,hp,hm,ha,hb⟩ := ch r old
  refine ⟨i,hi,p,hp,hm,ha,?_⟩
  simpa only [active,ite_eq_left ht,ite_eq_left hs,pre r hr i hi] using hb

end SHEUnified
