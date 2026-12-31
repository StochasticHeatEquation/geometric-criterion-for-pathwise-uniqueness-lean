import CellOriginalEquation20
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable TopologicalSpace SHEUnified.G20Cells
open scoped NNReal ENNReal Topology Classical
open Unified.Theory11
namespace SHEUnified.G20Desc
variable {Ω Ξ : Type*} [m : MeasurableSpace Ω] [mΞ : MeasurableSpace Ξ]
  {P : Measure Ω} [IsProbabilityMeasure P] {F : Filtration ℝ≥0 m}
  {α : Unified.Stable.Index} {R : Measure Ξ} [IsProbabilityMeasure R] {H : Filtration ℝ≥0 mΞ}
  {D : Finset ℤ} {Z : Ω → Cells D} {M : MarkedPRM α R H} {π : Ξ → Ω}
  {C : ↥D → Set ℝ}

variable {τ : Ω → WithTop ℝ≥0} {a : Ω → State D}
  {L : Model D} {X : Ω → VectorPath D} {Y : Ξ → VectorPath D}

def JumpUpdate (L : Model D) (z : Cells D) (s : ℝ≥0) (x : VectorPath D) : Prop :=
  ∀ t, s < t → ∀ i, x t i = Function.leftLim x t i +
    L.e i * L.b (Function.leftLim x t i) * dj (z i) t / L.l

lemma placed_meas {U : Set ℝ} (hu : MeasurableSet U) {h : TM → ℝ} (hh : Measurable h) :
    Measurable (place U h) :=
  Measurable.ite (active_meas hu) (hh.comp erase_meas) measurable_const

lemma jump_ratio {ν : Measure Point} (i : ↥D) {I w : Trace} {x : VectorPath D}
    (hz : JumpLaw ν (siteField (zone L i)) w)
    (hi : JumpLaw ν (place (zone L i) (scalar L i x)) I) {t : ℝ≥0} (ht : 0 < t) :
    dj I t = L.e i * L.b (Function.leftLim x t i) * dj w t / L.l := by
  by_cases e : ∀ p : Point, p.1 = t → ν {p} = 0
  · rw [hi.empty t ht e,hz.empty t ht e,mul_zero,zero_div]
  push Not at e
  obtain ⟨p,rfl,hp⟩ := e
  rw [hi.atom p ht hp,hz.atom p ht hp]
  by_cases ha : p ∈ active (zone L i)
  · rw [place,ite_eq_left ha,siteField]
    change 0 < p.1 ∧ p.2.1 ∈ zone L i ∧ 0 < p.2.2 at ha
    rw [ite_eq_left ha]
    rfl
  rw [place,ite_eq_right ha,siteField]
  change ¬ (0 < p.1 ∧ p.2.1 ∈ zone L i ∧ 0 < p.2.2) at ha
  rw [ite_eq_right ha,mul_zero,zero_div]

/-- Recover the value at each jump from the past and the *original*
increment, also when the observation time itself is random. -/
theorem Realizes.jump_update (r : Realizes P F Z (zone L) M π)
    (cz : ∀ᵐ ω ∂P, ∀ i, IsCadlag (Z ω i))
    (cy : ∀ ξ, IsCadlag (Y ξ))
    (pr : ∀ i, ∃ I, Compensated M (rawSite L i Y) I ∧
      (∀ ξ, IsCadlag (fun t => I t ξ)) ∧
      ∀ᵐ ξ ∂R, SiteEq L i (τ (π ξ)) (Y ξ) (fun t => I t ξ))
    (hd : ∀ ξ i (s t : ℝ≥0), s < t →
      Tendsto (fun v => ∫ u in Ioc s v, heat L (Y ξ u) i ∂clock) (𝓝[<] t)
        (𝓝 (∫ u in Ioc s t, heat L (Y ξ u) i ∂clock))) :
    ∀ᵐ ξ ∂R, ∀ s : ℝ≥0, τ (π ξ) = ↑s → JumpUpdate L (Z (π ξ)) s (Y ξ) := by
  have : H.IsComplete R := r.complete
  have aux (i : ↥D) : ∀ᵐ ξ ∂R, ∀ s : ℝ≥0, τ (π ξ) = ↑s → ∀ t, s < t →
      Y ξ t i = Function.leftLim (Y ξ) t i + L.e i * L.b (Function.leftLim (Y ξ) t i) *
        dj (Z (π ξ) i) t / L.l := by
    obtain ⟨I,hi,ci,eq⟩ := pr i
    have hz := random_jumps M (h := fun _ => siteField (zone L i)) (x := fun ξ => Z (π ξ) i)
      (ae_of_all _ fun _ => siteField_meas (zone_meas L i)) (r.integral i)
      ((r.lift cz).mono fun _ h => h i)
    have hj := random_jumps M (h := fun ξ => place (zone L i) (scalar L i (Y ξ)))
      (x := fun ξ t => I t ξ)
      (ae_of_all _ fun ξ => placed_meas (zone_meas L i) (scalar_meas L i (cy ξ)))
      hi.isIntegral (ae_of_all _ ci)
    filter_upwards [hz,hj,eq] with ξ h1 h2 h3 s hs t ht
    have : (𝓝[<] t).NeBot := nhdsLT_neBot_of_exists_lt ⟨s,ht⟩
    have h4 : Function.leftLim (Y ξ) t i = Y ξ s i +
        (∫ u in Ioc s t, heat L (Y ξ u) i ∂clock) +
        (Function.leftLim (fun v => I v ξ) t - I s ξ) := by
      apply tendsto_nhds_unique ((continuous_apply i).continuousAt.tendsto.comp
        ((cy ξ).tendsto_nhdsLT_leftLim t))
      apply ((tendsto_const_nhds.add (hd ξ i s t ht)).add
        (((ci ξ).tendsto_nhdsLT_leftLim t).sub_const _)).congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds ht)] with v hv
      exact (h3 s v hs.le (show s < v from hv).le).symm
    rw [h3 s t hs.le ht.le,← jump_ratio i h1 h2 (lt_of_le_of_lt bot_le ht),h4,dj]
    ring
  filter_upwards [ae_all_iff.mpr aux] with ξ h s hs t ht i
  exact h i s hs t ht

/-- An everywhere measurable version of reading the input at a bounded
random time. Equality needs right continuity only on the path in question. -/
def valueAt (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) (ω : Ω)
    (i : ↥D) (u : ℝ≥0) :=
  limUnder atTop fun n => Z ω i (min v (cutApprox (boundedStop τ v) n ω + u))

lemma valueAt_meas (hτ : IsStoppingTime F τ) (hz : CellAdapted F Z) (v : ℝ≥0)
    (i : ↥D) (u : ℝ≥0) :
    Measurable[F v] (fun ω => valueAt Z τ v ω i u) := by
  let : MeasurableSpace Ω := F v
  let g := fun t ω => Z ω i (min v (t+u))
  have hg (t) : Measurable[F v] (g t) := (hz i _).mono (F.mono (min_le_left v _)) le_rfl
  have h := grid_meas (m := F v) (F := fun _ => F v) (monotone_const)
    (fun _ => le_rfl) (boundedStop_meas (F := fun t => F t) F.mono' hτ v) hg
  exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (h n).stronglyMeasurable)).measurable

omit m in
lemma valueAt_eq {ω : Ω} (cz : ∀ i, IsCadlag (Z ω i)) (v : ℝ≥0) (i : ↥D) (r : ℝ≥0) :
    valueAt Z τ v ω i r = clipped Z τ v ω i r := by
  apply Tendsto.limUnder_eq
  obtain ⟨h1,h2⟩ := tendsto_nhdsWithin_iff.mp (cutApprox_tendsto (boundedStop τ v) ω)
  refine (isRightContinuous_iff_continuousWithinAt_Ici.mp (cz i).isRightContinuous
    (min v ((boundedStop τ v ω).untopD 0+r))).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_const_nhds.min (h1.add tendsto_const_nhds),?_⟩)
  exact h2.mono fun _ hω => min_le_min le_rfl (add_le_add_left hω r)

def available (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) (ω : Ω) : Cells D :=
  fun i r => valueAt Z τ v ω i r - valueAt Z τ v ω i 0

def gap (n : ℕ) : ℝ≥0 := 1 / ((n:ℝ≥0)+1)
lemma gap_zero : Tendsto gap atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma gap_pos (n : ℕ) : 0 < gap n := by unfold gap; positivity

def delay (τ : Ω → WithTop ℝ≥0) (v : ℝ≥0) (ω : Ω) (n : ℕ) :=
  v - (cutApprox (boundedStop τ v) n ω + gap n)

omit m in
lemma delay_left {ω : Ω} {s v : ℝ≥0} (hs : τ ω = ↑s) (h : s < v) :
    Tendsto (fun n => s + delay τ v ω n) atTop (𝓝[<] v) := by
  have eq : (boundedStop τ v ω).untopD 0 = s := by
    rw [boundedStop,hs,min_eq_left (WithTop.coe_le_coe.mpr h.le)]
    rfl
  obtain ⟨h1,h2⟩ := tendsto_nhdsWithin_iff.mp (cutApprox_tendsto (boundedStop τ v) ω)
  rw [eq] at h1 h2
  have hd := (tendsto_const_nhds (x := v)).sub (h1.add gap_zero)
  rw [add_zero] at hd
  have he := (tendsto_const_nhds (x := s)).add hd
  rw [add_tsub_cancel_of_le h.le] at he
  refine tendsto_nhdsWithin_iff.mpr ⟨he,?_⟩
  filter_upwards [h2] with n hn
  have hl : s < cutApprox (boundedStop τ v) n ω + gap n :=
    (show s ≤ _ from hn).trans_lt (lt_add_of_pos_right _ (gap_pos n))
  change s + (v - _) < v
  by_cases hp : cutApprox (boundedStop τ v) n ω + gap n ≤ v
  · exact (add_lt_add_left hl _).trans_eq (add_tsub_cancel_of_le hp)
  rw [tsub_eq_zero_of_le (le_of_not_ge hp),add_zero]
  exact h

abbrev Read (D : Finset ℤ) := State D × Cells D → VectorPath D
def Causal (f : Read D) := ∀ a w z u, (∀ i, EqOn (w i) (z i) (Iic u)) →
  f (a,w) u = f (a,z) u

def approaching (f : Read D) (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0) (a : Ω → State D)
    (v : ℝ≥0) (ω : Ω) :=
  limUnder atTop fun n => f (pastValue a τ v ω,available Z τ v ω) (delay τ v ω n)

lemma approaching_meas {f : Read D} (mf : Measurable f) (hτ : IsStoppingTime F τ)
    (hz : CellAdapted F Z) (ha : Measurable[hτ.measurableSpace] a) (v : ℝ≥0) :
    Measurable[F v] (approaching f Z τ a v) := by
  have mw : Measurable[F v] (available Z τ v) := by
    let : MeasurableSpace Ω := F v
    exact Measurable.of_eval fun i => Measurable.of_eval fun u =>
      (valueAt_meas (m := m) hτ hz v i u).sub (valueAt_meas (m := m) hτ hz v i 0)
  have ma := pastValue_meas hτ (fun A hA => ((hτ.measurableSet _).mp (ha hA)).2) v
  let : MeasurableSpace Ω := F v
  let g := fun n t ω => f (pastValue a τ v ω,available Z τ v ω) (v - (t + gap n))
  have hg (n t) : Measurable[F v] (g n t) :=
    (measurable_pi_apply _).comp (mf.comp (ma.prodMk mw))
  have h (n) := grid_meas (m := F v) (F := fun _ => F v) monotone_const
    (fun _ => le_rfl) (boundedStop_meas (F := fun t => F t) F.mono' hτ v) (hg n) n
  exact (StronglyMeasurable.limUnder (l := atTop) (fun n => (h n).stronglyMeasurable)).measurable

omit m in
lemma approaching_eq {f : Read D} (hf : Causal f) {ω : Ω} (cz : ∀ i, IsCadlag (Z ω i))
    {s v : ℝ≥0} (hs : τ ω = ↑s) (h : s < v) {y : VectorPath D} (cy : IsCadlag y)
    (hr : ∀ u, y (s+u) = f (a ω,futureCells (Z ω) s) u) :
    approaching f Z τ a v ω = Function.leftLim y v := by
  have he : available Z τ v ω = G20Cells.observed Z τ v ω := by
    funext i u
    simp only [available,G20Cells.observed,valueAt_eq cz]
  have htv : τ ω ≤ ↑v := hs.le.trans (WithTop.coe_le_coe.mpr h.le)
  have ha : pastValue a τ v ω = a ω := indicator_of_mem htv _
  have hl := delay_left hs h
  apply Tendsto.limUnder_eq
  apply ((cy.tendsto_nhdsLT_leftLim v).comp hl).congr'
  filter_upwards [hl.eventually self_mem_nhdsWithin] with n hn
  have hk : τ ω + ↑(delay τ v ω n) ≤ ↑v := by
    rw [hs,← WithTop.coe_add,WithTop.coe_le_coe]
    exact (show s + delay τ v ω n < v from hn).le
  change y (s + delay τ v ω n) = _
  rw [hr,ha,he]
  symm
  apply hf
  intro i
  have ha' := observed_prefix (Z := Z) hk i
  unfold atCut at ha'
  rw [hs] at ha'
  exact ha'

def currentJump (Z : Ω → Cells D) (v : ℝ≥0) (ω : Ω) (i : ↥D) :=
  Z ω i v - limUnder atTop (fun n => Z ω i (v - gap n))

omit m in
lemma currentJump_eq {v : ℝ≥0} (hv : 0 < v) {ω : Ω} (cz : ∀ i, IsCadlag (Z ω i))
    (i : ↥D) : currentJump Z v ω i = dj (Z ω i) v := by
  have ht : Tendsto (fun n => v - gap n) atTop (𝓝[<] v) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,Eventually.of_forall fun n => tsub_lt_self hv (gap_pos n)⟩
    simpa using (tendsto_const_nhds (x := v)).sub gap_zero
  exact congrArg (fun z => Z ω i v - z) (((cz i).tendsto_nhdsLT_leftLim v).comp ht).limUnder_eq

lemma currentJump_meas (hz : CellAdapted F Z) (v : ℝ≥0) (i : ↥D) :
    Measurable[F v] (fun ω => currentJump Z v ω i) := by
  have hm (n) : Measurable[F v] (fun ω => Z ω i (v - gap n)) :=
    (hz i _).mono (F.mono tsub_le_self) le_rfl
  let : MeasurableSpace Ω := F v
  exact (hz i v).sub (StronglyMeasurable.limUnder (l := atTop)
    (fun n => (hm n).stronglyMeasurable)).measurable

/-- Absolute-time reader, using only the given filtration. The strict
past determines the left limit and the current original jump completes it. -/
def originalPath (L : Model D) (f : Read D) (Z : Ω → Cells D) (τ : Ω → WithTop ℝ≥0)
    (a : Ω → State D) (ω : Ω) (v : ℝ≥0) : State D :=
  if τ ω < ↑v then
    let y := approaching f Z τ a v ω
    fun i => y i + L.e i * L.b (y i) * currentJump Z v ω i / L.l
  else pastValue a τ v ω

theorem original_adapted {f : Read D} (mf : Measurable f) (hτ : IsStoppingTime F τ)
    (hz : CellAdapted F Z) (ha : Measurable[hτ.measurableSpace] a) :
    Adapted F (fun v ω => originalPath L f Z τ a ω v) := by
  intro v
  have ma := pastValue_meas hτ (fun A hA => ((hτ.measurableSet _).mp (ha hA)).2) v
  have my := approaching_meas mf hτ hz ha v
  have mj := currentJump_meas hz v
  obtain ⟨k,hk⟩ := L.lip
  have ht := hτ.measurableSet_lt v
  let : MeasurableSpace Ω := F v
  refine Measurable.ite ht ?_ ma
  apply Measurable.of_eval
  intro i
  have mi := (measurable_pi_apply i).comp my
  exact mi.add (((measurable_const.mul (hk.continuous.measurable.comp mi)).mul
    (mj i)).div_const _)

omit m in
theorem original_eq {f : Read D} (hf : Causal f) {ω : Ω} (cz : ∀ i, IsCadlag (Z ω i))
    {s : ℝ≥0} (hs : τ ω = ↑s) {y : VectorPath D} (cy : IsCadlag y)
    (hy : y s = a ω) (hu : JumpUpdate L (Z ω) s y)
    (hr : ∀ u, y (s+u) = f (a ω,futureCells (Z ω) s) u) :
    originalPath L f Z τ a ω = fun t => if s ≤ t then y t else 0 := by
  funext t
  rcases lt_trichotomy s t with h|h|h
  · have ht : τ ω < ↑t := hs.trans_lt (WithTop.coe_lt_coe.mpr h)
    rw [originalPath,ite_eq_left ht,ite_eq_left h.le,approaching_eq hf cz hs h cy hr]
    funext i
    simp only [currentJump_eq (lt_of_le_of_lt bot_le h) cz]
    exact (hu t h i).symm
  · subst t
    rw [originalPath,ite_eq_right (not_lt.mpr hs.ge),ite_eq_left le_rfl,hy]
    exact indicator_of_mem hs.le _
  · have hb : τ ω > ↑t := (WithTop.coe_lt_coe.mpr h).trans_eq hs.symm
    rw [originalPath,ite_eq_right (not_lt.mpr hb.le),ite_eq_right (not_le.mpr h)]
    exact indicator_of_notMem (not_le.mpr hb) _

#check Realizes.jump_update
#print axioms Realizes.jump_update
#check valueAt_meas
#print axioms valueAt_meas
#check approaching_meas
#print axioms approaching_meas
#check original_adapted
#print axioms original_adapted
#check original_eq
#print axioms original_eq
end SHEUnified.G20Desc
end
