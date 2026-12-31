import Unified.VisitPair.Drivers

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
namespace Unified.VisitPair

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {s t : ℝ≥0} {X Y : Paths.Process Ω}
    {D : Type*} [MeasurableSpace D] {ρ : Measure D} [IsProbabilityMeasure ρ]
    {N : Ω → D} {f : State × D → State} {B : Set ℝ} {A : Set State}
    {z c w e q : ℝ} {T : State → ℝ}

def income (B : Set ℝ) (T : State → ℝ) (q c w : ℝ) (I Y : State) :=
  if T Y ≤ q ∧ c*w ≤ mass B I then diff B I Y else 0

def window (Y : Paths.Process Ω) (t : ℝ≥0) (B : Set ℝ) (T : State → ℝ) (q c w : ℝ) :=
  {ω | T (Y t ω) ≤ q ∧ c/2*w ≤ mass B (Y t ω)}

def active (A : Set State) (w : ℝ) :=
  {p : Starts | p.2 ∈ A ∧ total p.1 - total p.2 ≤ w}

def observe (A : Set State) (B : Set ℝ) (T : State → ℝ) (q c w : ℝ)
    (f : State × D → State) (p : Starts × D) :=
  (active A w).indicator (fun a => income B T q c w (f (intermediate B a,p.2))
    (f (a.2,p.2))) p.1

theorem meas_observe (ha : MeasurableSet A) (hb : MeasurableSet B)
    (mt : Measurable T) (mf : Measurable f) (q c w : ℝ) :
    Measurable (observe A B T q c w f) := by
  have mm : Measurable total := meas_mass MeasurableSet.univ
  have mk : MeasurableSet (active A w) := (ha.preimage measurable_snd).inter
    (measurableSet_le ((mm.comp measurable_fst).sub (mm.comp measurable_snd))
      measurable_const)
  have mi : Measurable (fun p : Starts × D => f (intermediate B p.1,p.2)) :=
    mf.comp (((meas_mid hb).comp measurable_fst).prodMk measurable_snd)
  have my : Measurable (fun p : Starts × D => f (p.1.2,p.2)) :=
    mf.comp (measurable_fst.snd.prodMk measurable_snd)
  have mg := (measurableSet_le (mt.comp my) (measurable_const (a:=q))).inter
    (measurableSet_le (measurable_const (a:=c*w)) ((meas_mass hb).comp mi))
  have md := ((meas_mass hb).comp mi).sub ((meas_mass hb).comp my)
  classical
  have hpay : Measurable (fun p : Starts × D =>
      income B T q c w (f (intermediate B p.1,p.2)) (f (p.1.2,p.2))) :=
    Measurable.ite mg md measurable_const
  convert hpay.indicator (mk.preimage measurable_fst) using 1
  funext p
  by_cases hp : p.1 ∈ active A w <;> simp [observe,hp]

/-- Physical form of the unit observation, before multiplication by w.
Here e is uniform and is indexed by the original mass, never by total ν. -/
def NormalizedFirst (ρ : Measure D) (f : State × D → State)
    (A : Set State) (B : Set ℝ) (T : State → ℝ) (q c w e : ℝ) : Prop :=
  ∀ μ ∈ A, ∀ ν : State, ν.toMeasure Bᶜ = 0 → total ν ≤ w →
    c*(total ν/w) - e ≤
      ∫ i, w⁻¹ * income B T q c w (f (μ+ν,i)) (f (μ,i)) ∂ρ

omit [MeasurableSpace D] in
theorem zero_income (μ ν : State) (h : total ν = 0) (f : State × D → State)
    (B : Set ℝ) (T : State → ℝ) (q c w : ℝ) (i : D) :
    income B T q c w (f (μ+ν,i)) (f (μ,i)) = 0 := by
  simp [income,diff,total_zero h]

theorem restart_lower (p : Pair P F X Y z) (r : Cut P ρ X Y s t N f)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (mt : Measurable T)
    (hw : 0 < w) (he : 0 ≤ e) (h : NormalizedFirst ρ f A B T q c w e)
    (hi : Integrable (fun ω => observe A B T q c w f (past X Y s ω,N ω)) P) :
    c * (∫ ω in kept (Y s ⁻¹' A) X Y s w, Z X Y s B ω ∂P) - w*e ≤
      ∫ ω, observe A B T q c w f (past X Y s ω,N ω) ∂P := by
  let G := kept (Y s ⁻¹' A) X Y s w
  have mg : MeasurableSet G := F.le s _ (kept_meas p (p.ay s ha) w)
  have ig := ((p.intZ s hb).indicator mg).const_mul c
  have ig' : Integrable (fun ω => c*G.indicator (Z X Y s B) ω - w*e) P :=
    ig.sub (integrable_const _)
  have e₁ : (∫ ω, c*G.indicator (Z X Y s B) ω - w*e ∂P) =
      c * (∫ ω in G, Z X Y s B ω ∂P) - w*e := by
    rw [integral_sub ig (integrable_const _),integral_const_mul,integral_indicator mg]
    simp
  rw [← e₁]
  refine r.integrate (meas_observe ha hb mt r.read q c w) hi ig' ?_
  filter_upwards [p.ord] with ω ho
  let a := past X Y s ω
  have heq : total (restrictGap B a) = Z X Y s B ω := gap_start B a (ho s)
  by_cases hG : ω ∈ G
  · have hk : a ∈ active A w := hG
    have hm : total (restrictGap B a) ≤ w :=
      heq.trans_le ((diff_bounds (ho s) B).2.trans hk.2)
    have h₀ := h a.2 hk.1 (restrictGap B a) (gap_carried hb a) hm
    rw [heq,integral_const_mul,← div_eq_inv_mul] at h₀
    have h₁ := (le_div_iff₀ hw).mp h₀
    rw [indicator_of_mem hG]
    change _ ≤ ∫ i, observe A B T q c w f (a,i) ∂ρ
    simp only [observe, indicator_of_mem hk, intermediate]
    convert h₁ using 1
    field_simp
  · have hk : a ∉ active A w := hG
    rw [indicator_of_notMem hG]
    change _ ≤ ∫ i, observe A B T q c w f (a,i) ∂ρ
    simp only [observe, indicator_of_notMem hk, integral_zero, mul_zero, zero_sub]
    exact neg_nonpos.mpr (mul_nonneg hw.le he)

omit [IsProbabilityMeasure P] in
theorem observed_bounds (p : Pair P F X Y z) (r : Cut P ρ X Y s t N f)
    (hb : MeasurableSet B) (A : Set State) (T : State → ℝ) (q c w : ℝ) :
    ∀ᵐ ω ∂P, let O := observe A B T q c w f (past X Y s ω,N ω)
      0 ≤ O ∧ O ≤ Z X Y t B ω ∧
      O ≤ (window Y t B T q c w).indicator (Z X Y t B) ω +
        {ω | c/2*w < M X Y t ω}.indicator (M X Y t) ω := by
  have hy := r.compare hb measurable_snd (meas_mid hb)
    (p.ord.mono fun ω h => (mid_bounds B (past X Y s ω) (h s)).1)
  have hx := r.compare hb (meas_mid hb) measurable_fst
    (p.ord.mono fun ω h => (mid_bounds B (past X Y s ω) (h s)).2)
  filter_upwards [p.ord,hy,hx,r.lower,r.upper] with ω ho h₁ h₂ yl xu
  let I := f (intermediate B (past X Y s ω),N ω)
  have b₁ : mass B (Y t ω) ≤ mass B I := by rw [yl]; exact h₁
  have b₂ : mass B I ≤ mass B (X t ω) := by rw [xu]; exact h₂
  have hz : 0 ≤ Z X Y t B ω ∧ Z X Y t B ω ≤ M X Y t ω := diff_bounds (ho t) B
  have hm := hz.1.trans hz.2
  let E := window Y t B T q c w
  let D₁ := {ω | c/2*w < M X Y t ω}
  have n₁ : 0 ≤ E.indicator (Z X Y t B) ω := by
    by_cases h : ω ∈ E <;> simp [h,hz.1]
  have n₂ : 0 ≤ D₁.indicator (M X Y t) ω := by
    by_cases h : ω ∈ D₁ <;> simp [h,hm]
  have easy : 0 ≤ (0:ℝ) ∧ 0 ≤ Z X Y t B ω ∧
      0 ≤ E.indicator (Z X Y t B) ω + D₁.indicator (M X Y t) ω :=
    ⟨le_rfl,hz.1,add_nonneg n₁ n₂⟩
  dsimp only [observe]
  by_cases hG : past X Y s ω ∈ active A w
  · rw [indicator_of_mem hG]
    change let O := income B T q c w I (f (Y s ω,N ω))
           0 ≤ O ∧ O ≤ Z X Y t B ω ∧
            O ≤ E.indicator (Z X Y t B) ω + D₁.indicator (M X Y t) ω
    rw [← yl]
    by_cases hw : T (Y t ω) ≤ q ∧ c*w ≤ mass B I
    · simp only [income,ite_eq_left hw]
      have h₃ : diff B I (Y t ω) ≤ Z X Y t B ω := sub_le_sub b₂ le_rfl
      refine ⟨sub_nonneg.mpr b₁,h₃,?_⟩
      by_cases hd : ω ∈ D₁
      · rw [indicator_of_mem hd]
        exact (h₃.trans hz.2).trans (le_add_of_nonneg_left n₁)
      · have hb' : M X Y t ω ≤ c/2*w := le_of_not_gt hd
        have h₄ : mass B I - mass B (Y t ω) ≤ M X Y t ω := h₃.trans hz.2
        have hw' : ω ∈ E := ⟨hw.1,by linarith [hw.2]⟩
        rw [indicator_of_mem hw']
        exact h₃.trans (le_add_of_nonneg_right n₂)
    · simp only [income,ite_eq_right hw]
      exact easy
  · rw [indicator_of_notMem hG]
    exact easy

theorem biased_first_point (p : Pair P F X Y z) (r : Cut P ρ X Y s t N f)
    (hs : s ≤ 2) (ht : t ≤ 2) (hz : 0 < z)
    (ha : MeasurableSet A) (hb : MeasurableSet B) (mt : Measurable T)
    (hc : 0 < c) (hw : 0 < w) (he : 0 ≤ e)
    (h : NormalizedFirst ρ f A B T q c w e) :
    c * (∫ ω in Y s ⁻¹' A, piB X Y s B ω ∂Q P X Y z) -
      loss c w e z ((Q P X Y z).real (exceed X Y w))
        ((Q P X Y z).real (exceed X Y (c/2*w))) ≤
    ∫ ω in window Y t B T q c w, piB X Y t B ω ∂Q P X Y z := by
  have hon := observed_bounds p r hb A T q c w
  have hi : Integrable (fun ω => observe A B T q c w f (past X Y s ω,N ω)) P := by
    refine (p.intZ t hb).mono'
      ((meas_observe ha hb mt r.read q c w).comp
        (r.mpast.prodMk r.noise)).aestronglyMeasurable ?_
    filter_upwards [hon] with ω hω
    rw [Real.norm_of_nonneg hω.1]
    exact hω.2.1
  have mv : MeasurableSet[F t] (window Y t B T q c w) :=
    (measurableSet_le (mt.comp (p.ay t)) measurable_const).inter
      (measurableSet_le measurable_const ((meas_mass hb).comp (p.ay t)))
  exact transfer p hz hs ht (p.ay s ha) mv hb hb hc.le (hon.mono fun _ hω => hω.1)
    (restart_lower p r ha hb mt hw he h hi) (hon.mono fun _ hω => hω.2.2)

end Unified.VisitPair
