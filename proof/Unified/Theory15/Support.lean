import Unified.Theory15.Net
import Mathlib.MeasureTheory.Measure.Support

/-! Countable observation of returning centres at a fixed terminal time.
The cluster set uses only the geometry of boxes, not the terminal hit event. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Unified.Theory15

variable {Ω : Type*} {K : ℝ → ℕ → Set Ω} {D : Set ℝ} {T b : ℝ}

def interval (T b : ℝ) (x : ℝ) (j : ℕ) :=
  Ioo (x - radius T b j) (x + radius T b j)

/-- Accumulation of marked centres with the entire physical interval inside U. -/
def cluster (K : ℝ → ℕ → Set Ω) (D : Set ℝ) (T b : ℝ) (w : Ω) : Set ℝ :=
  {y | ∀ U ∈ 𝓝 y, ∃ᶠ j in atTop, ∃ x ∈ D, w ∈ K x j ∧ interval T b x j ⊆ U}

theorem cluster_of_windows (hb : 0 < b) (sb : b < 1) {w : Ω} {y : ℝ}
    (h : ∀ᶠ n : ℕ in atTop, ∃ x ∈ D, ∃ j : ℕ, n - n/2 ≤ j ∧ j < n ∧
      w ∈ K x j ∧ |y-x| < radius T b j) :
    y ∈ cluster K D T b w := by
  intro U hu
  obtain ⟨l,r,⟨ly,yr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have z := radius_zero T hb sb
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((z.eventually
    (gt_mem_nhds (show 0 < (y-l)/2 by linarith))).and
      (z.eventually (gt_mem_nhds (show 0 < (r-y)/2 by linarith))))
  apply frequently_atTop.mpr
  intro m
  obtain ⟨n,⟨x,dx,j,lo,_,box,near⟩,big⟩ :=
    (h.and (eventually_ge_atTop (2*(m+N)))).exists
  have small : radius T b j < (y-l)/2 ∧ radius T b j < (r-y)/2 := hN j (by omega)
  refine ⟨j,by omega,x,dx,box,?_⟩
  rintro u ⟨lu,ur⟩
  apply sub
  obtain ⟨p,q⟩ := abs_lt.mp near
  constructor <;> linarith [small.1,small.2]

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {G : Filtration ℕ m} {Γ : Ω → Set ℝ} {V : ℝ → ℕ → Ω → ℝ}

/-- Local constants may depend on the compact set. No exceptional set
is intersected over uncountably many spatial points or terminal times. -/
theorem global_windows (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (est : ∀ N : ℕ, ∃ A C, ZoomBounds P G Γ K V (-(N:ℝ)) N T b A C) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ w ∂P, Γ w ⊆ cluster K D T b w := by
  choose A C z using est
  have ex (N : ℕ) := (z N).return_windows
    (by linarith [(Nat.cast_nonneg (α := ℝ) N)]) ht hb sb
  choose d hd using ex
  refine ⟨⋃ N, d N, countable_iUnion (fun N => (hd N).1), ?_⟩
  filter_upwards [ae_all_iff.mpr (fun N => (hd N).2.2)] with w hw
  intro y hy
  obtain ⟨N,hN⟩ := exists_nat_gt |y|
  have iy : y ∈ Icc (-(N:ℝ)) N := Ioo_subset_Icc_self (abs_lt.mp hN)
  apply cluster_of_windows hb sb
  filter_upwards [hw N 1 zero_lt_one] with n hn
  obtain ⟨x,dx,j,lo,up,k,hx⟩ := hn y ⟨hy,iy⟩
  exact ⟨x,mem_iUnion.mpr ⟨N,dx⟩,j,lo,up,k,by simpa using hx⟩

def flag (E : Set Ω) := E.indicator (fun _ => (1 : ℝ))

/-- The observation E may be boundary hitting or positive mass. -/
structure Detection (P : Measure Ω) (G : Filtration ℕ m) (K : ℝ → ℕ → Set Ω)
    (T b : ℝ) (E : Set ℝ → Set Ω) : Prop where
  pre : ∀ l r : ℝ, l < r → AEStronglyMeasurable[⨆ j, G j] (flag (E (Ioo l r))) P
  lower : ∃ δ : ℝ, 0 < δ ∧ ∀ j x, ∀ᵐ w ∂P, w ∈ K x j →
    δ ≤ P[flag (E (interval T b x j)) | G j] w
  mono : ∀ U W, U ⊆ W → E U ⊆ E W

variable {E : Set ℝ → Set Ω}

theorem flag_integrable {S : Set Ω}
    (h : AEStronglyMeasurable[⨆ j, G j] (flag S) P) :
    Integrable (flag S) P :=
  (integrable_const (1:ℝ)).mono' (h.mono (iSup_le G.le))
    (ae_of_all _ fun w => by by_cases hw : w ∈ S <;> simp [flag,hw])

theorem Detection.read (e : Detection P G K T b E) (ht : 0 < T) (hb : 0 < b)
    (hd : D.Countable) {l r : ℝ} (lr : l < r) :
    ∀ᵐ w ∂P, (∃ᶠ j in atTop, ∃ x ∈ D, w ∈ K x j ∧ interval T b x j ⊆ Ioo l r) →
      w ∈ E (Ioo l r) := by
  obtain ⟨δ,pδ,lower⟩ := e.lower
  have pre := e.pre l r lr
  have i := flag_integrable pre
  have eq := condExp_of_aestronglyMeasurable' (iSup_le G.le) pre i
  have bound (j : ℕ) (x : ℝ) : ∀ᵐ w ∂P, w ∈ K x j → interval T b x j ⊆ Ioo l r →
      δ ≤ P[flag (E (Ioo l r)) | G j] w := by
    by_cases sub : interval T b x j ⊆ Ioo l r
    · have rad : 0 < radius T b j := by unfold radius; positivity
      have small := flag_integrable (e.pre (x-radius T b j) (x+radius T b j) (by linarith))
      have cmp := condExp_mono (m := G j) small i (ae_of_all _
        (indicator_le_indicator_of_subset (e.mono _ _ sub) (fun _ => zero_le_one)))
      filter_upwards [cmp,lower j x] with w h hw k _
      exact (hw k).trans h
    · exact ae_of_all _ fun _ _ h => (sub h).elim
  have allj (j : ℕ) : ∀ᵐ w ∂P, ∀ x ∈ D, w ∈ K x j → interval T b x j ⊆ Ioo l r →
      δ ≤ P[flag (E (Ioo l r)) | G j] w :=
    (ae_ball_iff hd).mpr fun x _ => bound j x
  filter_upwards [ae_all_iff.mpr allj, tendsto_ae_condExp (μ := P) (ℱ := G)
    (flag (E (Ioo l r))), eq] with w hw lim hEq freq
  have f : ∃ᶠ j in atTop, δ ≤ P[flag (E (Ioo l r)) | G j] w := by
    apply freq.mono
    rintro j ⟨x,dx,k,sub⟩
    exact hw j x dx k sub
  have h := (ge_of_tendsto_of_frequently lim f).trans hEq.le
  by_contra no
  exact pδ.not_ge (by simpa [flag,no] using h)

theorem Detection.all_open (e : Detection P G K T b E) (ht : 0 < T) (hb : 0 < b)
    (hd : D.Countable) :
    ∀ᵐ w ∂P, ∀ y ∈ cluster K D T b w, ∀ U ∈ 𝓝 y, w ∈ E U := by
  have pair (l r : ℚ) : ∀ᵐ w ∂P, (l:ℝ) < r →
      (∃ᶠ j in atTop, ∃ x ∈ D, w ∈ K x j ∧ interval T b x j ⊆ Ioo (l:ℝ) r) →
      w ∈ E (Ioo (l:ℝ) r) := by
    by_cases h : (l:ℝ) < r
    · exact (e.read ht hb hd h).mono (fun _ hw _ => hw)
    · exact ae_of_all _ fun _ p => (h p).elim
  filter_upwards [ae_all_iff.mpr fun l => ae_all_iff.mpr (pair l)] with w hw
  intro y hy U hu
  obtain ⟨a,c,⟨ay,yc⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  obtain ⟨l,al,ly⟩ := exists_rat_btwn ay
  obtain ⟨r,yr,rc⟩ := exists_rat_btwn yc
  exact e.mono _ _ ((Ioo_subset_Ioo al.le rc.le).trans sub)
    (hw l r (ly.trans yr) (hy _ (isOpen_Ioo.mem_nhds ⟨ly,yr⟩)))

/-- Identification of the random closed boundary by the countable
box dictionary, with the forward inclusion into the limiting support. -/
theorem identify (ht : 0 < T) (hb : 0 < b) (sb : b < 1)
    (est : ∀ N : ℕ, ∃ A C, ZoomBounds P G Γ K V (-(N:ℝ)) N T b A C)
    (closed : ∀ w, IsClosed (Γ w)) (B : Ω → Measure ℝ)
    (hits : Detection P G K T b (fun U => {w | (Γ w ∩ U).Nonempty}))
    (mass : Detection P G K T b (fun U => {w | 0 < B w U})) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ w ∂P,
      Γ w = cluster K D T b w ∧ Γ w ⊆ (B w).support := by
  obtain ⟨D,hd,ret⟩ := global_windows ht hb sb est
  refine ⟨D,hd,?_⟩
  filter_upwards [ret,hits.all_open ht hb hd,mass.all_open ht hb hd] with w hw hh hm
  refine ⟨Subset.antisymm hw ?_,fun y hy => (Measure.mem_support_iff_forall _).mpr (hm y (hw hy))⟩
  intro y hy
  by_contra no
  obtain ⟨x,hx,nx⟩ := hh y hy _ ((closed w).isOpen_compl.mem_nhds no)
  exact nx hx

#print axioms global_windows
#print axioms Detection.all_open
#print axioms identify

open scoped ENNReal

/-- For a rational pair of nested intervals, use a deterministic dictionary
for the hit tests. Only a finite *liminf* of the expected costs is needed.
The compact cutoff bound is the conclusion of Geometry.vagueMass. -/
structure Cutoff (P : Measure Ω) (G : Filtration ℕ m) (Γ : Ω → Set ℝ)
    (B : Ω → Measure ℝ) (T b : ℝ) (U O : Set ℝ) where
  box : ℕ → ℝ → ℕ → Set Ω
  dict : Set ℝ
  count : dict.Countable
  hits : ∀ L, Detection P G (box L) T b (fun V => {w | (Γ w ∩ V).Nonempty})
  cost : ℕ → Ω → ℝ≥0∞
  meas : ∀ n, Measurable (cost n)
  finite : liminf (fun n => ∫⁻ w, cost n w ∂P) atTop < ∞
  mass : ℕ → Ω → ℝ≥0∞
  vague : ∀ᵐ w ∂P, B w U ≤ liminf (fun n => mass n w) atTop
  loss : ℕ → ℝ≥0∞
  small : Tendsto loss atTop (𝓝 0)
  bound : ∀ L, ∀ᵐ w ∂P, ∀ᶠ n in atTop,
    (∀ x ∈ dict, interval T b x n ⊆ O → w ∉ box L x n) →
      mass n w ≤ loss L * cost n w

theorem Cutoff.vanish {B : Ω → Measure ℝ} {l r : ℝ} {U : Set ℝ}
    (s : Cutoff P G Γ B T b U (Ioo l r)) (ht : 0 < T) (hb : 0 < b) (lr : l < r) :
    ∀ᵐ w ∂P, Γ w ∩ Ioo l r = ∅ → B w U = 0 := by
  have fin := ae_lt_top (Measurable.liminf s.meas)
    ((lintegral_liminf_le (μ := P) (u := atTop) s.meas).trans_lt s.finite).ne
  filter_upwards [fin,s.vague,ae_all_iff.mpr s.bound,
    ae_all_iff.mpr (fun L => (s.hits L).read ht hb s.count lr)] with w hw low bd read miss
  have z := ENNReal.Tendsto.mul_const s.small (Or.inr hw.ne)
  rw [zero_mul] at z
  refine nonpos_iff_eq_zero.mp (ge_of_tendsto z ?_)
  filter_upwards [s.small.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < ∞ by simp))] with L hL
  have absent : ∀ᶠ n in atTop, ¬ ∃ x ∈ s.dict, w ∈ s.box L x n ∧
      interval T b x n ⊆ Ioo l r := by
    by_contra bad
    exact Set.Nonempty.ne_empty (read L bad) miss
  refine low.trans ?_
  change liminf _ atTop ≤ s.loss L * liminf (fun n => s.cost n w) atTop
  rw [← ENNReal.liminf_const_mul_of_ne_top (show s.loss L ≠ ∞ from
    ne_of_lt (show s.loss L < ∞ from hL))]
  refine liminf_le_liminf ?_
  filter_upwards [absent,bd L] with n no small
  exact small fun x dx sub k => no ⟨x,dx,k,sub⟩

theorem support_eq {B : Ω → Measure ℝ} {J : Filtration ℕ m} {β : ℝ}
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pβ : 0 < β)
    (est : ∀ N : ℕ, ∃ A C, ZoomBounds P G Γ K V (-(N:ℝ)) N T b A C)
    (closed : ∀ w, IsClosed (Γ w))
    (hits : Detection P G K T b (fun U => {w | (Γ w ∩ U).Nonempty}))
    (mass : Detection P G K T b (fun U => {w | 0 < B w U}))
    (tail : ∀ a l r c : ℚ, (a:ℝ) < l → (l:ℝ) < r → (r:ℝ) < c →
      Nonempty (Cutoff P J Γ B T β (Ioo (l:ℝ) r) (Ioo (a:ℝ) c))) :
    ∃ D : Set ℝ, D.Countable ∧ ∀ᵐ w ∂P,
      (B w).support = Γ w ∧ Γ w = cluster K D T b w := by
  obtain ⟨D,hd,forward⟩ := identify ht hb sb est closed B hits mass
  have each (a l r c : ℚ) : ∀ᵐ w ∂P, (a:ℝ) < l → (l:ℝ) < r → (r:ℝ) < c →
      Γ w ∩ Ioo (a:ℝ) c = ∅ → B w (Ioo (l:ℝ) r) = 0 := by
    by_cases h : (a:ℝ) < l ∧ (l:ℝ) < r ∧ (r:ℝ) < c
    · obtain ⟨s⟩ := tail a l r c h.1 h.2.1 h.2.2
      exact (s.vanish ht pβ (h.1.trans (h.2.1.trans h.2.2))).mono fun _ hw _ _ _ => hw
    · exact ae_of_all _ fun _ al lr rc => (h ⟨al,lr,rc⟩).elim
  refine ⟨D,hd,?_⟩
  filter_upwards [forward,ae_all_iff.mpr fun a => ae_all_iff.mpr fun l =>
    ae_all_iff.mpr fun r => ae_all_iff.mpr (each a l r)] with w hw cut
  refine ⟨Subset.antisymm ?_ hw.2,hw.1⟩
  intro y hy
  by_contra no
  obtain ⟨u,v,⟨uy,yv⟩,sub⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp ((closed w).isOpen_compl.mem_nhds no)
  obtain ⟨a,ua,ay⟩ := exists_rat_btwn uy
  obtain ⟨l,al,ly⟩ := exists_rat_btwn ay
  obtain ⟨c,yc,cv⟩ := exists_rat_btwn yv
  obtain ⟨r,yr,rc⟩ := exists_rat_btwn yc
  have miss : Γ w ∩ Ioo (a:ℝ) c = ∅ := eq_empty_of_forall_notMem fun _ h =>
    sub (Ioo_subset_Ioo ua.le cv.le h.2) h.1
  exact ((Measure.mem_support_iff_forall _).mp hy _ (isOpen_Ioo.mem_nhds ⟨ly,yr⟩)).ne'
    (cut a l r c al (ly.trans yr) rc miss)

#print axioms Cutoff.vanish
#print axioms support_eq

end Unified.Theory15
