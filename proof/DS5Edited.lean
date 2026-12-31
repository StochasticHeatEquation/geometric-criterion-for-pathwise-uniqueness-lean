import Unified.BridgeCompensated
import Unified.BridgeField
import Unified.PoissonUnit

/-! One causal mark replacement, using the production compensated integral.
    On C a point (τ,y,z) is changed to (τ,y,w). Outside C the witness
    coordinates are unused, so the absent-point case needs no finite time. -/
noncomputable section
open MeasureTheory Set Filter Topology Unified Unified.Stable
open scoped NNReal ENNReal
namespace DS5.Edited
set_option maxHeartbeats 1400000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {T : Ω → Ω} {C : Set Ω} {τ : Ω → ℝ≥0}
  {y z w : Ω → ℝ} {g : Ω × Point → ℝ}

/-- Agreement event by event, modulo a null set depending on the event. -/
def agree (P : Measure Ω) (C : Set Ω) {X : Type*} (x y : Ω → X) : MeasurableSpace X where
  MeasurableSet' S := ∀ᵐ ω ∂P, ω ∈ C → (x ω ∈ S ↔ y ω ∈ S)
  measurableSet_empty := ae_of_all _ fun _ _ => Iff.rfl
  measurableSet_compl _ h := h.mono fun _ hw hc => not_congr (hw hc)
  measurableSet_iUnion f h := by
    filter_upwards [ae_all_iff.mpr h] with ω hw
    intro hc
    simp only [mem_iUnion]
    exact exists_congr fun i => hw i hc

/-- The restriction to the strict past is essential. No current-time
    filtration event is required to be invariant. -/
def Past (P : Measure Ω) (F : Filtration ℝ≥0 m) (T : Ω → Ω) (C : Set Ω) (τ : Ω → ℝ≥0) :=
  ∀ t : ℝ≥0, ∀ A, MeasurableSet[F t] A →
    ∀ᵐ ω ∂P, ω ∈ C → t < τ ω → (T ω ∈ A ↔ ω ∈ A)

theorem pre_jump (hp : Past P F T C τ) (pos : ∀ᵐ ω ∂P, ω ∈ C → 0 < τ ω)
    (hg : MarkedPredictable F g) (v : Ω → ℝ × ℝ) :
    ∀ᵐ ω ∂P, ω ∈ C → g (T ω,τ ω,v ω) = g (ω,τ ω,v ω) := by
  let x := fun ω => (τ ω,T ω)
  let b := fun ω => (τ ω,ω)
  have he : F.predictable ≤ agree P C x b := by
    apply measurableSpace_le_predictable_of_measurableSet
    · intro A _
      change ∀ᵐ ω ∂P, ω ∈ C → (x ω ∈ ({⊥} : Set ℝ≥0) ×ˢ A ↔ b ω ∈ ({⊥} : Set ℝ≥0) ×ˢ A)
      filter_upwards [pos] with ω hw
      intro hc
      have ht : τ ω ≠ ⊥ := (hw hc).ne'
      exact ⟨fun h => (ht h.1).elim,fun h => (ht h.1).elim⟩
    · intro t A ha
      change ∀ᵐ ω ∂P, ω ∈ C → (x ω ∈ Ioi t ×ˢ A ↔ b ω ∈ Ioi t ×ˢ A)
      filter_upwards [hp t A ha] with ω hw
      intro hc
      exact ⟨fun h => ⟨h.1,(hw hc h.1).mp h.2⟩,fun h => ⟨h.1,(hw hc h.1).mpr h.2⟩⟩
  have he' : F.predictable.prod (inferInstance : MeasurableSpace (ℝ × ℝ)) ≤
      agree P C (fun ω => (x ω,v ω)) (fun ω => (b ω,v ω)) := by
    refine sup_le ?_ ?_
    · rintro _ ⟨A,hA,rfl⟩
      exact he A hA
    · rintro _ ⟨A,hA,rfl⟩
      exact ae_of_all _ fun _ _ => Iff.rfl
  have ht (r : ℚ) : ∀ᵐ ω ∂P, ω ∈ C →
      (g (T ω,τ ω,v ω) < (r:ℝ) ↔ g (ω,τ ω,v ω) < (r:ℝ)) :=
    he' _ (hg (measurableSet_Iio (a := (r:ℝ))))
  filter_upwards [ae_all_iff.mpr ht] with ω hw
  intro hc
  apply le_antisymm
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact hr'.not_ge ((hw r hc).mpr hr).le
  · by_contra! h
    obtain ⟨r,hr,hr'⟩ := exists_rat_btwn h
    exact hr'.not_ge ((hw r hc).mp hr).le

def pull (T : Ω → Ω) (g : Ω × Point → ℝ) := fun p : Ω × Point => g (T p.1,p.2)

theorem pull_pred (hT : ∀ t, Measurable[F t,F t] T) (hg : MarkedPredictable F g) :
    MarkedPredictable F (pull T g) := by
  have ht : Measurable[F.predictable,F.predictable] (fun s : ℝ≥0 × Ω => (s.1,T s.2)) := by
    rw [measurable_iff_comap_le, MeasurableSpace.comap_le_iff_le_map]
    apply measurableSpace_le_predictable_of_measurableSet
    · intro A ha
      exact measurableSet_predictable_singleton_bot_prod (𝓕:=F) (hT _ ha)
    · intro t A ha
      exact measurableSet_predictable_Ioi_prod (𝓕:=F) (hT t ha)
  let : MeasurableSpace (ℝ≥0 × Ω) := F.predictable
  unfold MarkedPredictable at hg ⊢
  have hmap : Measurable (fun p : (ℝ≥0 × Ω) × ℝ × ℝ => ((p.1.1,T p.1.2),p.2)) :=
    (ht.comp measurable_fst).prodMk measurable_snd
  have h := hg.comp hmap
  exact h

variable {a : Index}

theorem eventual_clip (a : Index) (H : Point → ℝ) (p : Point) :
    ∀ᶠ n : ℕ in atTop, p ∈ (exhaustion a n).carrier ∧ clipMark n (H p) = H p := by
  obtain ⟨k,hk⟩ := mem_iUnion.mp (show p ∈ ⋃ n, spanningSets (intensity a) n by
    rw [iUnion_spanningSets]; exact mem_univ _)
  obtain ⟨j,hj⟩ := exists_nat_ge |H p|
  filter_upwards [eventually_ge_atTop k,eventually_ge_atTop j] with n hn hn'
  have hh := abs_le.mp (hj.trans (Nat.cast_le.mpr hn'))
  exact ⟨monotone_spanningSets _ hn hk,by rw [clipMark,min_eq_right hh.2,max_eq_right hh.1]⟩

/-- A literal signed identity for the very same compensation and truncation as
    Stable.primitive. The threshold works at every time, including the jump. -/
theorem primitive_edit (a : Index) {N N' : Measure Point}
    (hn : ∀ n, N (exhaustion a n).carrier < ∞)
    (hn' : ∀ n, N' (exhaustion a n).carrier < ∞)
    {H : Point → ℝ} (hm : Measurable H) {p p' : Point} (ht : p'.1 = p.1)
    (edit : N' + Measure.dirac p = N + Measure.dirac p') :
    ∀ᶠ n : ℕ in atTop, ∀ t, primitive a N' H n t = primitive a N H n t +
      if p.1 ≤ t then H p' - H p else 0 := by
  classical
  filter_upwards [eventual_clip a H p,eventual_clip a H p'] with n hp hp'
  intro t
  let S := (exhaustion a n).carrier ∩ {q : Point | q.1 ≤ t}
  let f := fun q => clipMark n (H q)
  have left : IntegrableOn f S N := (clipMark_integrable (hn n).ne hm n).mono_set inter_subset_left
  have right : IntegrableOn f S N' := (clipMark_integrable (hn' n).ne hm n).mono_set inter_subset_left
  have di (r : Point) : IntegrableOn f S (Measure.dirac r) :=
    clipMark_integrable (measure_ne_top _ _) hm n
  have e := congrArg (fun M : Measure Point => ∫ q in S, f q ∂M) edit
  rw [Measure.restrict_add,Measure.restrict_add,integral_add_measure right (di p),
    integral_add_measure left (di p'),setIntegral_dirac,setIntegral_dirac] at e
  have h₁ : p ∈ S ↔ p.1 ≤ t := and_iff_right hp.1
  have h₂ : p' ∈ S ↔ p.1 ≤ t := by simp [S,hp'.1,ht]
  have ep : f p = H p := hp.2
  have ep' : f p' = H p' := hp'.2
  simp only [h₁,h₂,ep,ep'] at e
  change (∫ q in S, f q ∂N') - (∫ q in S, f q ∂intensity a) =
    ((∫ q in S, f q ∂N) - (∫ q in S, f q ∂intensity a)) +
      if p.1 ≤ t then H p' - H p else 0
  split_ifs at e ⊢ <;> linarith

variable [IsProbabilityMeasure P] {D : MarkedPRM a P F}

def Change (D : MarkedPRM a P F) (T : Ω → Ω) (C : Set Ω)
    (τ : Ω → ℝ≥0) (y z w : Ω → ℝ) : Prop :=
  ∀ᵐ ω ∂P, (ω ∉ C → D.N (T ω) = D.N ω) ∧ (ω ∈ C →
    0 < τ ω ∧ 0 < z ω ∧ z ω < w ω ∧
    D.N (T ω) + Measure.dirac (τ ω,y ω,z ω) =
      D.N ω + Measure.dirac (τ ω,y ω,w ω))

def step (C : Set Ω) (τ : Ω → ℝ≥0) (v : Ω → ℝ) (t : ℝ≥0) (ω : Ω) :=
  if τ ω ≤ t then C.indicator v ω else 0

def diff (g : Ω × Point → ℝ) (τ : Ω → ℝ≥0) (y z w : Ω → ℝ) (ω : Ω) :=
  g (ω,τ ω,y ω,w ω) - g (ω,τ ω,y ω,z ω)

theorem edited_primitives (hT : QuasiMeasurePreserving T P P)
    (hp : Past P F T C τ) (hc : Change D T C τ y z w) (hg : MarkedPredictable F g) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ t,
      primitive a (D.N (T ω)) (fun p => g (T ω,p)) n t =
      primitive a (D.N ω) (fun p => g (T ω,p)) n t + step C τ (diff g τ y z w) t ω := by
  have pos : ∀ᵐ ω ∂P, ω ∈ C → 0 < τ ω := hc.mono fun _ h he => (h.2 he).1
  filter_upwards [hc,D.finite_on_exhaustion,hT.ae D.finite_on_exhaustion,
    pre_jump hp pos hg (fun ω => (y ω,z ω)),pre_jump hp pos hg (fun ω => (y ω,w ω))]
    with ω h hn hn' hz hw
  by_cases he : ω ∈ C
  · have hh := primitive_edit a hn hn' (H:=fun p => g (T ω,p))
      (hg.measurable.comp (measurable_const.prodMk measurable_id))
      (p:=(τ ω,y ω,z ω)) (p':=(τ ω,y ω,w ω)) rfl (h.2 he).2.2.2
    filter_upwards [hh] with n h' t
    simpa only [step,indicator_of_mem he,diff,hz he,hw he] using h' t
  · exact Eventually.of_forall fun _ _ => by simp [step,he,h.1 he]

theorem real_limit {f : ℕ → ℝ} {x : ℝ}
    (h : ∀ᶠ k in atTop, |f k - x| ≤ (1/2:ℝ)^k) : Tendsto f atTop (𝓝 x) := by
  have h0 := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num : (1/2:ℝ) < 1)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h,h0.eventually (gt_mem_nhds hε)] with n hn he
  rw [Real.dist_eq]
  exact hn.trans_lt he

variable [F.IsComplete P] [F.IsRightContinuous] {I : ℝ≥0 → Ω → ℝ}

/-- Compare two independent sequences of approximation errors using a common
    subsequence. Neither a law-preserving edit nor a new PRM under P is assumed. -/
theorem edited_compensated (hT : QuasiMeasurePreserving T P P)
    (causal : ∀ t, Measurable[F t,F t] T) (hp : Past P F T C τ)
    (hc : Change D T C τ y z w) (hi : Compensated D g I) :
    ∃ J, Compensated D (pull T g) J ∧
      ∀ᵐ ω ∂P, ∀ t, I t (T ω) = J t ω + step C τ (diff g τ y z w) t ω := by
  have hg := hi.predictable
  have cost : LocalCost a P (pull T g) := fun t => hT.ae (hi.localCost t)
  obtain ⟨J,hJ,-⟩ := (D.exists_compensated_iff (pull_pred causal hg)).mpr cost
  refine ⟨J,hJ,?_⟩
  have atN (N : ℕ) : ∀ᵐ ω ∂P, ∀ t ≤ (N:ℝ≥0),
      I t (T ω) = J t ω + step C τ (diff g τ y z w) t ω := by
    obtain ⟨j,hj,h1⟩ := ucp_subsequence (P:=P) (T:=(N:ℝ≥0))
      (f:=fun n t ω => primitive a (D.N ω) (fun p => g (ω,p)) n t)
      (g:=I) (hi.isIntegral N)
    obtain ⟨k,hk,h2⟩ := ucp_subsequence (P:=P) (T:=(N:ℝ≥0))
      (f:=fun n t ω => primitive a (D.N ω) (fun p => g (T ω,p)) (j n) t)
      (g:=J) (fun ε he => (hJ.isIntegral N ε he).comp hj.tendsto_atTop)
    filter_upwards [hT.ae h1,h2,edited_primitives hT hp hc hg] with ω hm hn he
    intro t ht
    have ha := real_limit (f:=fun i => primitive a (D.N (T ω)) (fun p => g (T ω,p)) (j i) t)
      (x:=I t (T ω)) (hm.mono fun _ h => h t ht)
    have hb := real_limit (f:=fun i => primitive a (D.N ω) (fun p => g (T ω,p)) (j (k i)) t)
      (x:=J t ω) (hn.mono fun _ h => h t ht)
    exact tendsto_nhds_unique
      ((ha.comp hk.tendsto_atTop).congr'
        (((hj.tendsto_atTop.comp hk.tendsto_atTop).eventually he).mono fun _ h => h t))
      (hb.add_const (step C τ (diff g τ y z w) t ω))
  filter_upwards [ae_all_iff.mpr atN] with ω hw
  intro t
  obtain ⟨N,hN⟩ := exists_nat_ge t
  exact hw N t hN

/-- The regularized coefficient is evaluated at a nonnegative predictable
    left density. Its value outside the active interval is exactly zero. -/
def coeff (A : Set ℝ) (ξ γ : ℝ) (y : ℝ) (r : ℝ≥0) :=
  A.indicator (fun _ => ((r:ℝ) + ξ)^γ - ξ^γ) y

def test (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω) (f : ℝ → ℝ)
    (p : Ω × Point) :=
  f p.2.2.1 * coeff A ξ γ p.2.2.1 (u p.2.1 p.1 p.2.2.1) * max p.2.2.2 0

def impulse (A : Set ℝ) (ξ γ : ℝ) (u : Paths.Field Ω)
    (τ : Ω → ℝ≥0) (y z w : Ω → ℝ) (ω : Ω) :=
  (w ω - z ω) * coeff A ξ γ (y ω) (u (τ ω) ω (y ω))

/-- Source for every signed test. Only the amplitude at the old input
    appears in the impulse; time and spatial location do not change. -/
theorem regular_test (hT : QuasiMeasurePreserving T P P)
    (causal : ∀ t, Measurable[F t,F t] T) (hp : Past P F T C τ)
    (hc : Change D T C τ y z w) {A : Set ℝ} {ξ γ : ℝ}
    {u : Paths.Field Ω} {f : ℝ → ℝ} (hi : Compensated D (test A ξ γ u f) I) :
    ∃ J, Compensated D (test A ξ γ (fun s ω => u s (T ω)) f) J ∧
      ∀ᵐ ω ∂P, ∀ t, I t (T ω) = J t ω +
        step C τ (fun r => f (y r) * impulse A ξ γ u τ y z w r) t ω := by
  obtain ⟨J,hJ,he⟩ := edited_compensated hT causal hp hc hi
  refine ⟨J,hJ,?_⟩
  filter_upwards [hc,he] with ω hh hω
  intro t
  rw [hω t]
  by_cases ha : ω ∈ C
  · obtain ⟨_,hz,hw,_⟩ := hh.2 ha
    have eq : diff (test A ξ γ u f) τ y z w ω =
        f (y ω) * impulse A ξ γ u τ y z w ω := by
      simp only [diff,test,impulse,max_eq_left hz.le,max_eq_left (hz.trans hw).le]
      ring
    simp only [step,indicator_of_mem ha,eq]
  · simp [step,ha]

#print axioms pre_jump
#print axioms pull_pred
#print axioms eventual_clip
#print axioms primitive_edit
#print axioms edited_primitives
#print axioms real_limit
#print axioms edited_compensated
#print axioms regular_test
end DS5.Edited
