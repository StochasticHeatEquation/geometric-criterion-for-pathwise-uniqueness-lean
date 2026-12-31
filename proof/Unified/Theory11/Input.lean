import Unified.Theory11.Existence
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

noncomputable section
open Set Filter MeasureTheory
open scoped NNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {c s t : ℝ} {x y : ℝ → State D}

lemma segment_continuous (h : Segment P c s t x) : ContinuousOn x (Icc s t) :=
  fun u hu => (hasDerivWithinAt_pi.mpr (h u hu)).continuousWithinAt

lemma segment_right (h : Segment P c s t x) (u) (hu : u ∈ Ico s t) :
    HasDerivWithinAt x (drift P c (x u)) (Ici u) u := by
  apply (hasDerivWithinAt_pi.mpr (h u ⟨hu.1,hu.2.le⟩)).mono_of_mem_nhdsWithin
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hu.2)]
    with r hr hrt
  exact ⟨hu.1.trans hr, le_of_lt hrt⟩

/-- Jointly continuous solution operator on the fixed horizon, clamped
outside it. No probabilistic measurability assumption on the flow is used. -/
theorem continuous_arc (P : Model D) (c H : ℝ) (hH : 0 ≤ H) :
    ∃ A : State D × ℝ → State D, Continuous A ∧
      ∀ a, A (a,0) = a ∧ Segment P c 0 H (fun r => A (a,r)) := by
  choose f hf hd using (fun a : State D => segment_exists P c hH a)
  obtain ⟨K,hK⟩ := drift_lipschitz P c
  let clip (r : ℝ) := min H (max 0 r)
  have hm (r) : clip r ∈ Icc 0 H :=
    ⟨le_min hH (le_max_left _ _), min_le_left _ _⟩
  have he (r) (hr : r ∈ Icc 0 H) : clip r = r := by
    simp [clip, max_eq_right hr.1, min_eq_right hr.2]
  let A (p : State D × ℝ) := f p.1 (clip p.2)
  refine ⟨A, ?_, ?_⟩
  · apply continuous_prod_of_continuous_lipschitzWith A
      ⟨Real.exp (K * H), (Real.exp_pos _).le⟩
    · intro a
      exact (segment_continuous (hd a)).comp_continuous
        (show Continuous clip by unfold clip; fun_prop) hm
    · intro r
      apply LipschitzWith.of_dist_le_mul
      intro a b
      have h := dist_le_of_trajectories_ODE (v := fun _ => drift P c)
        (fun _ => hK) (segment_continuous (hd a)) (segment_right (hd a))
        (segment_continuous (hd b)) (segment_right (hd b))
        (show dist (f a 0) (f b 0) ≤ dist a b by rw [hf,hf]) _ (hm r)
      rw [sub_zero] at h
      change dist (f a (clip r)) (f b (clip r)) ≤ Real.exp (K * H) * dist a b
      rw [mul_comm]
      exact h.trans (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hm r).2 K.val_nonneg)) dist_nonneg)
  · intro a
    have ha (r) (hr : r ∈ Icc 0 H) : A (a,r) = f a r := congrArg (f a) (he r hr)
    refine ⟨(ha 0 ⟨le_rfl,hH⟩).trans (hf a), ?_⟩
    intro r hr i
    change HasDerivWithinAt (fun v => A (a,v) i) (drift P c (A (a,r)) i) (Icc 0 H) r
    rw [ha r hr]
    exact (hd a r hr i).congr_of_mem (fun q hq => congrFun (ha q hq) i) hr

variable {H : ℝ} {A : State D × ℝ → State D}

/-- Evaluate a finite input using only marks up to the requested time. -/
def readPath (P : Model D) (A : State D × ℝ → State D) (u : ℝ) :
    List (Mark D) → ℝ → State D → State D
  | [], s, a => A (a,u-s)
  | m :: ms, s, a => if u < m.time then A (a,u-s) else
      readPath P A u ms m.time (jump P m (A (a,m.time-s)))

set_option maxHeartbeats 600000 in
lemma arc_eq (hc : 0 ≤ c) (hA : ∀ a, A (a,0) = a ∧ Segment P c 0 H (fun r => A (a,r)))
    (hx : Segment P c s t x) (ht : t - s ≤ H) (u : ℝ) (hu : u ∈ Icc s t) :
    A (x s,u-s) = x u := by
  let y := fun r => A (x s,r-s)
  have hy : Segment P c s t y := by
    intro r hr i
    have maps : MapsTo (fun v => v - s) (Icc s t) (Icc 0 H) :=
      fun v hv => ⟨sub_nonneg.mpr hv.1, by linarith [hv.2]⟩
    have hsub : HasDerivWithinAt (fun v => v - s) 1 (Icc s t) r :=
      ((hasDerivAt_id r).sub_const s).hasDerivWithinAt
    have outer : HasDerivWithinAt (fun v => A (x s,v) i) (drift P c (y r) i) (Icc 0 H) (r-s) :=
      (hA (x s)).2 (r-s) (maps hr) i
    have hd := HasDerivWithinAt.comp_of_eq (h := fun v : ℝ => v - s) r outer hsub maps rfl
    rw [mul_one] at hd
    exact hd
  have he : y s = x s := by simp [y, (hA (x s)).1]
  exact le_antisymm (segment_order hc hy hx he.le u hu) (segment_order hc hx hy he.ge u hu)

theorem readPath_eq (hc : 0 ≤ c) (hA : ∀ a, A (a,0) = a ∧ Segment P c 0 H (fun r => A (a,r)))
    {ms : List (Mark D)} {a : State D} (times : Ordered t ms s)
    (hx : Follows P c t x ms s a) (ht : t - s ≤ H) (u : ℝ) (hu : u ∈ Icc s t) :
    readPath P A u ms s a = x u := by
  induction ms generalizing s a with
  | nil =>
    rw [Follows] at hx
    rw [readPath, ← hx.2.1]
    exact arc_eq hc hA hx.2.2 ht u hu
  | cons m ms ih =>
    rw [Ordered] at times
    rw [Follows] at hx
    obtain ⟨hs,f,fa,hf,hpre,htail⟩ := hx
    have hm := times.2.le_end
    have hstep := arc_eq hc hA hf (by linarith : m.time - s ≤ H)
    rw [fa] at hstep
    rw [readPath]
    split
    · rename_i h
      exact (hstep u ⟨hu.1,h.le⟩).trans (hpre u ⟨hu.1,h⟩).symm
    · rename_i h
      rw [hstep m.time ⟨hs,le_rfl⟩]
      exact ih times.2 htail (by linarith) ⟨not_lt.mp h,hu.2⟩

variable {Ω : Type*} [MeasurableSpace Ω]

def Observable (m : Ω → Mark D) : Prop :=
  Measurable (fun ω => (m ω).time) ∧ Measurable (fun ω => (m ω).site) ∧
    Measurable (fun ω => (m ω).z)

lemma measurable_jump (P : Model D) {m : Ω → Mark D} (hm : Observable m)
    {a : Ω → State D} (ha : Measurable a) :
    Measurable (fun ω => jump P (m ω) (a ω)) := by
  obtain ⟨K,hK⟩ := P.lip
  apply measurable_pi_iff.mpr
  intro i
  have hi := measurable_pi_iff.mp ha i
  unfold jump
  exact hi.add (Measurable.ite (measurableSet_eq_fun measurable_const hm.2.1)
    (((hm.2.2.mul measurable_const).mul (hK.continuous.measurable.comp hi)).div_const _)
    measurable_const)

/-- A fixed finite number of marks, with random times, sites and sizes.
The evaluation time and the starting time and vector may all be random. -/
theorem measurable_readPath (P : Model D) (hA : Continuous A)
    (ms : List (Ω → Mark D)) (hm : ∀ m ∈ ms, Observable m)
    {u s : Ω → ℝ} {a : Ω → State D} (hu : Measurable u) (hs : Measurable s)
    (ha : Measurable a) :
    Measurable (fun ω => readPath P A (u ω) (ms.map (fun m => m ω)) (s ω) (a ω)) := by
  induction ms generalizing s a with
  | nil =>
    simp only [List.map_nil, readPath]
    exact hA.measurable.comp (ha.prodMk (hu.sub hs))
  | cons m ms ih =>
    have h := hm m List.mem_cons_self
    simp only [List.map_cons, readPath]
    refine Measurable.ite (measurableSet_lt hu h.1)
      (hA.measurable.comp (ha.prodMk (hu.sub hs))) ?_
    apply ih (fun q hq => hm q (List.mem_cons_of_mem _ hq)) h.1
    exact measurable_jump P h (hA.measurable.comp (ha.prodMk (h.1.sub hs)))

#print axioms continuous_arc
#print axioms readPath_eq
#print axioms measurable_readPath

/-- A non-retained mark makes no update. An accepted mark still carries
its original time, site and size. The upper endpoint belongs to the band. -/
def band (ε M : ℝ) : List (Mark D) → List (Mark D)
  | [] => []
  | m :: ms => if ε < m.z ∧ m.z ≤ M then m :: band ε M ms else band ε M ms

lemma ordered_band (ε M : ℝ) {ms : List (Mark D)} (h : Ordered t ms s) :
    Ordered t (band ε M ms) s := by
  induction ms generalizing s with
  | nil => exact h
  | cons m ms ih =>
    rw [Ordered] at h
    have ht := ih h.2
    rw [band]
    split
    · rw [Ordered]; exact ⟨h.1,ht⟩
    · generalize band ε M ms = rest at ht ⊢
      cases rest with
      | nil => exact h.1.trans ht.le_end
      | cons n ns =>
        rw [Ordered] at ht ⊢
        exact ⟨h.1.trans ht.1,ht.2⟩

/-- Truncating the input at the first strictly future mark leaves the
readout unchanged. This includes all ties at u. -/
theorem causal (P : Model D) (A : State D × ℝ → State D) (u : ℝ)
    (ms : List (Mark D)) (s : ℝ) (a : State D) :
    readPath P A u (ms.takeWhile fun m => decide (m.time ≤ u)) s a =
      readPath P A u ms s a := by
  induction ms generalizing s a with
  | nil => rfl
  | cons m ms ih =>
    by_cases h : u < m.time
    · simp [readPath, h, not_le.mpr h]
    · simp [readPath, h, le_of_not_gt h, ih]

lemma measurable_band (P : Model D) (hA : Continuous A) (ε M : ℝ)
    (ms : List (Ω → Mark D)) (hm : ∀ m ∈ ms, Observable m)
    {u s : Ω → ℝ} {a : Ω → State D} (hu : Measurable u) (hs : Measurable s)
    (ha : Measurable a) :
    Measurable (fun ω => readPath P A (u ω) (band ε M (ms.map (fun m => m ω))) (s ω) (a ω)) := by
  induction ms generalizing s a with
  | nil =>
    simp only [List.map_nil, band, readPath]
    exact hA.measurable.comp (ha.prodMk (hu.sub hs))
  | cons m ms ih =>
    have h := hm m List.mem_cons_self
    have tail := fun q (hq : q ∈ ms) => hm q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, band, apply_ite (readPath P A _), ite_apply, readPath]
    refine Measurable.ite ((measurableSet_lt measurable_const h.2.2).inter
      (measurableSet_le h.2.2 measurable_const)) ?_ (ih tail hs ha)
    refine Measurable.ite (measurableSet_lt hu h.1)
      (hA.measurable.comp (ha.prodMk (hu.sub hs))) ?_
    exact ih tail h.1 (measurable_jump P h (hA.measurable.comp (ha.prodMk (h.1.sub hs))))

theorem measurable_random_length (P : Model D) (hA : Continuous A) (ε M : ℝ)
    (ms : ℕ → List (Ω → Mark D)) (hm : ∀ n, ∀ m ∈ ms n, Observable m)
    {N : Ω → ℕ} (hN : Measurable N) {u s : Ω → ℝ} {a : Ω → State D}
    (hu : Measurable u) (hs : Measurable s) (ha : Measurable a) :
    Measurable (fun ω => readPath P A (u ω)
      (band ε M ((ms (N ω)).map (fun m => m ω))) (s ω) (a ω)) := by
  have h : Measurable (fun p : Ω × ℕ => readPath P A (u p.1)
      (band ε M ((ms p.2).map (fun m => m p.1))) (s p.1) (a p.1)) :=
    measurable_from_prod_countable_left (fun n => measurable_band P hA ε M (ms n) (hm n) hu hs ha)
  exact h.comp (measurable_id.prodMk hN)

#print axioms causal
#print axioms measurable_random_length

/-- A single operator works for every finite ordered input on every
interval of length at most H. Evaluation includes accepted marks at u. -/
theorem finite_stable_reader (P : Model D) (α : Stable.Index) {ε M H : ℝ}
    (hε : 0 < ε) (hM : ε < M) (hH : 0 ≤ H) :
    let C := (∫ z in Ioc ε M, z ∂Stable.marks α) + compensation α M
    ∃ A : State D × ℝ → State D, Continuous A ∧
      ∀ (ms : List (Mark D)) (s t : ℝ), Ordered t ms s → t - s ≤ H →
      ∀ (a b : State D), a ≤ b →
        let X := fun u => readPath P A u (band ε M ms) s a
        let Y := fun u => readPath P A u (band ε M ms) s b
        Follows P C t X (band ε M ms) s a ∧ Follows P C t Y (band ε M ms) s b ∧
        ∀ u ∈ Icc s t, X u ≤ Y u ∧ (0 ≤ a → 0 ≤ X u) := by
  dsimp only
  rw [← compensation_split α hε hM]
  obtain ⟨A,hcont,hA⟩ := continuous_arc P (compensation α ε) H hH
  refine ⟨A,hcont,?_⟩
  intro ms s t times ht a b hab
  have hc := compensation_nonneg α hε
  have htimes := ordered_band ε M times
  have solves (v : State D) :
      Follows P (compensation α ε) t (fun u => readPath P A u (band ε M ms) s v)
        (band ε M ms) s v := by
    obtain ⟨f,hf⟩ := follows_exists P (compensation α ε) v htimes
    exact follows_eqOn hf htimes (fun u hu => readPath_eq hc hA htimes hf ht u hu)
  exact ⟨solves a,solves b,cell_cutoff_order hc (solves a) (solves b) hab⟩

#print axioms finite_stable_reader

end Unified.Theory11
