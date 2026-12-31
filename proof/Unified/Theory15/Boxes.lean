import Unified.Theory15.Support
import Unified.Theory15.Transfer

/-! Local tests at deterministic centres suffice even for exact-centre
recurrence. All exceptional sets below are taken with T fixed. -/
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology
noncomputable section
namespace Unified.Theory15

variable {T b M : ℝ}

def rationalCentres : Set ℝ := Set.range fun q : ℚ => (q : ℝ)

theorem rational_approx (y : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ rationalCentres, |y-x| < r := by
  obtain ⟨x,lo,hi⟩ := exists_rat_btwn (show y < y+r by linarith)
  refine ⟨x,⟨x,rfl⟩,abs_lt.mpr ?_⟩
  constructor <;> linarith

/-- On each path with exponential mass growth, infinitely many exact
returns force a cluster of rational-centred intervals for a larger box. -/
theorem rational_cluster (μ : ℕ → Measure ℝ) [∀ j, IsFiniteMeasure (μ j)]
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pm : 0 < M)
    {L : ℝ} (growth : ∀ᶠ j : ℕ in atTop, (μ j).real univ ≤ Real.exp (L*j))
    {y : ℝ} (ret : ∃ᶠ j in atTop, inside μ T b M y j)
    {U : Set ℝ} (hu : U ∈ 𝓝 y) :
    ∃ᶠ j in atTop, ∃ x ∈ rationalCentres, inside μ T b (4*M) x j ∧
      interval T b x j ⊆ U := by
  obtain ⟨l,r,⟨ly,yr⟩,sub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hu
  have z := radius_zero T hb sb
  have fine := (move_box μ ht hb pm (t := 1/2) (by norm_num) (by norm_num) growth).and
    ((z.eventually (gt_mem_nhds (show 0 < (y-l)/2 by linarith))).and
      (z.eventually (gt_mem_nhds (show 0 < (r-y)/2 by linarith))))
  apply (ret.and_eventually fine).mono
  rintro j ⟨box,mv,small,small'⟩
  have pr : 0 < radius T b j := by unfold radius; positivity
  obtain ⟨x,hx,near⟩ := rational_approx y (show 0 < radius T b j * (1/2:ℝ)^j by positivity)
  refine ⟨x,hx,mv y x (by rw [abs_sub_comm]; exact near.le) box,?_⟩
  have q := near.trans_le (mul_le_of_le_one_right pr.le
    (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
  obtain ⟨p₁,p₂⟩ := abs_lt.mp q
  change radius T b j < (y-l)/2 at small
  change radius T b j < (r-y)/2 at small'
  rintro u ⟨lu,ur⟩
  exact sub ⟨by linarith,by linarith⟩

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {G : Filtration ℕ m} {Γ : Ω → Set ℝ} {V : ℝ → ℕ → Ω → ℝ}

/-- The reverse implication does not need a limiting boundary measure. -/
theorem returns_imply_boundary (μ : Ω → ℕ → Measure ℝ) [∀ w j, IsFiniteMeasure (μ w j)]
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pm : 0 < M)
    (closed : ∀ w, IsClosed (Γ w))
    (growth : ∀ᵐ w ∂P, ∃ L : ℝ, ∀ᶠ j : ℕ in atTop, (μ w j).real univ ≤ Real.exp (L*j))
    (hits : Detection P G (marked μ T b (4*M)) T b (fun U => {w | (Γ w ∩ U).Nonempty})) :
    ∀ᵐ w ∂P, ∀ y : ℝ, (∃ᶠ j in atTop, inside (μ w) T b M y j) → y ∈ Γ w := by
  have dc : rationalCentres.Countable := countable_range _
  filter_upwards [growth,hits.all_open ht hb dc] with w hw detect
  obtain ⟨L,g⟩ := hw
  intro y ret
  have cl : y ∈ cluster (marked μ T b (4*M)) rationalCentres T b w :=
    fun _ hu => rational_cluster (μ w) ht hb sb pm g ret hu
  by_contra no
  obtain ⟨x,hx,nx⟩ := detect y cl _ ((closed w).isOpen_compl.mem_nhds no)
  exact nx hx

/-- One event for all spatial points, with no existential choice of a centre
in the final criterion. Hits need a lower bound only at the enlarged box. -/
theorem boundary_iff_returns (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (k : ℝ)
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pm : 0 < M) {R : ℝ}
    (budget : ∀ j : ℕ, let f := fun w => (X (T-T*b^j).toNNReal w : Measure ℝ).real univ;
      Integrable f P ∧ (∫ w, f w ∂P) ≤ R)
    (z : ∀ N : ℕ, ∃ A C, ZoomBounds P G Γ (marked (physical X T b k) T b M)
      V (-(N:ℝ)) N T b A C)
    (closed : ∀ w, IsClosed (Γ w))
    (hits : Detection P G (marked (physical X T b k) T b (4*(4*M))) T b
      (fun U => {w | (Γ w ∩ U).Nonempty})) :
    ∀ᵐ w ∂P, ∀ y : ℝ, y ∈ Γ w ↔ ∃ᶠ j in atTop,
      inside (physical X T b k w) T b (4*M) y j := by
  filter_upwards [physical_returns X k ht hb sb pm budget z,
    returns_imply_boundary (physical X T b k) ht hb sb (by positivity : 0 < 4*M)
      closed (physical_growth X k ht hb budget) hits] with w f g
  exact fun y => ⟨f y,g y⟩

#print axioms boundary_iff_returns

/-- Construct the reverse support input directly from pointwise off-box
bounds and an enlarged-box hit test. No test at a random centre is used.
The relation 'vague' is the compact lower bound from Geometry.vagueMass. -/
theorem physical_cutoff (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (k : ℝ)
    (ht : 0 < T) (hb : 0 < b) (sb : b < 1) {R : ℝ}
    (budget : ∀ j : ℕ, let f := fun w => (X (T-T*b^j).toNNReal w : Measure ℝ).real univ;
      Integrable f P ∧ (∫ w, f w ∂P) ≤ R)
    {a l r c : ℝ} (al : a < l) (rc : r < c)
    (B : Ω → Measure ℝ) (U : Set ℝ)
    (D W : ℕ → Ω → ℝ → ℝ≥0∞)
    (M : ℕ → ℝ) (pos : ∀ i, 0 < M i)
    (hits : ∀ i, Detection P G (marked (physical X T b k) T b (4 * M i)) T b
      (fun O => {w | (Γ w ∩ O).Nonempty}))
    (meas : ∀ n, Measurable (fun w => ∫⁻ y in Icc l r, W n w y))
    (finite : liminf (fun n => ∫⁻ w, (∫⁻ y in Icc l r, W n w y) ∂P) atTop < ∞)
    (vague : ∀ᵐ w ∂P, B w U ≤ liminf (fun n => ∫⁻ y in Icc l r, D n w y) atTop)
    (e : ℕ → ℝ≥0∞) (small : Tendsto e atTop (𝓝 0))
    (ef : ∀ i, e i ≠ ∞)
    (off : ∀ i n w y, y ∈ Icc l r →
      ¬ inside (physical X T b k w) T b (M i) y n → D n w y ≤ e i * W n w y) :
    Nonempty (Cutoff P G Γ B T b U (Ioo a c)) := by
  refine ⟨⟨fun i => marked (physical X T b k) T b (4 * M i),rationalCentres,
    countable_range _,hits,fun n w => ∫⁻ y in Icc l r, W n w y,meas,finite,
    fun n w => ∫⁻ y in Icc l r, D n w y,vague,e,small,?_⟩⟩
  intro i
  filter_upwards [physical_growth X k ht hb budget] with w hw
  obtain ⟨L,g⟩ := hw
  have z := radius_zero T hb sb
  filter_upwards [move_box (physical X T b k w) ht hb (pos i)
      (t := 1/2) (by norm_num) (by norm_num) g,
    z.eventually (gt_mem_nhds (show 0 < (l-a)/2 by linarith)),
    z.eventually (gt_mem_nhds (show 0 < (c-r)/2 by linarith))] with n mv hl hr
  change radius T b n < (l-a)/2 at hl
  change radius T b n < (c-r)/2 at hr
  intro absent
  have pr : 0 < radius T b n := by unfold radius; positivity
  have cmp (y : ℝ) (hy : y ∈ Icc l r) : D n w y ≤ e i * W n w y := by
    apply off i n w y hy
    intro insideY
    obtain ⟨x,hx,near⟩ := rational_approx y (show 0 < radius T b n * (1/2:ℝ)^n by positivity)
    refine absent x hx ?_ (mv y x (by rw [abs_sub_comm]; exact near.le) insideY)
    have q := near.trans_le (mul_le_of_le_one_right pr.le
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
    obtain ⟨p₁,p₂⟩ := abs_lt.mp q
    rintro u ⟨lu,ur⟩
    constructor <;> linarith [hy.1,hy.2]
  exact (setLIntegral_mono' measurableSet_Icc cmp).trans_eq
    (lintegral_const_mul' (e i) (W n w) (ef i))

#print axioms physical_cutoff

/-- Physical observation times, as in Geometry.preterminal. -/
def cuts (F : Filtration ℝ≥0 m) (ht : 0 < T) (hb : 0 < b) (sb : b < 1) :
    Filtration ℕ m :=
  ⟨fun j => F (T-T*b^j).toNNReal, fun _ _ h => F.mono (Real.toNNReal_mono
    (sub_le_sub_left (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hb.le sb.le h) ht.le) _)),
    fun _ => F.le _⟩

/-- Conditional support theorem in original coordinates. The visiting cuts
can use any spectral off-box ratio (in particular 2^(-d)), while the
approximating densities are tested at the actual half scales. -/
theorem physical_support (X : ℝ≥0 → Ω → FiniteMeasure ℝ) (k : ℝ)
    (F : Filtration ℝ≥0 m) (ht : 0 < T) (hb : 0 < b) (sb : b < 1) (pm : 0 < M)
    {R : ℝ} (budget : ∀ s : ℝ, 0 < s → s ≤ T →
      let f := fun w => (X (T-s).toNNReal w : Measure ℝ).real univ;
      Integrable f P ∧ (∫ w, f w ∂P) ≤ R)
    (B : Ω → Measure ℝ) (D W : ℕ → Ω → ℝ → ℝ≥0∞)
    (closed : ∀ w, IsClosed (Γ w))
    (est : ∀ N : ℕ, ∃ A C, ZoomBounds P (cuts F ht hb sb) Γ
      (marked (physical X T b k) T b M) V (-(N:ℝ)) N T b A C)
    (hits : Detection P (cuts F ht hb sb) (marked (physical X T b k) T b (4*(4*M))) T b
      (fun O => {w | (Γ w ∩ O).Nonempty}))
    (mass : Detection P (cuts F ht hb sb) (marked (physical X T b k) T b M) T b
      (fun O => {w | 0 < B w O}))
    (meas : ∀ l r : ℝ, ∀ n, Measurable (fun w => ∫⁻ y in Icc l r, W n w y))
    (finite : ∀ l r : ℝ, l < r →
      liminf (fun n => ∫⁻ w, (∫⁻ y in Icc l r, W n w y) ∂P) atTop < ∞)
    (vague : ∀ l p q r : ℝ, l < p → p < q → q < r →
      ∀ᵐ w ∂P, B w (Ioo p q) ≤ liminf (fun n => ∫⁻ y in Icc l r, D n w y) atTop)
    (H : ℕ → ℝ) (pos : ∀ i, 0 < H i)
    (halfHits : ∀ i, Detection P (cuts F ht (b := 1/2) (by norm_num) (by norm_num))
      (marked (physical X T (1/2) k) T (1/2) (4*H i)) T (1/2)
      (fun O => {w | (Γ w ∩ O).Nonempty}))
    (e : ℕ → ℝ≥0∞) (small : Tendsto e atTop (𝓝 0)) (ef : ∀ i, e i ≠ ∞)
    (off : ∀ i n w y, ¬ inside (physical X T (1/2) k w) T (1/2) (H i) y n →
      D n w y ≤ e i * W n w y) :
    ∀ᵐ w ∂P, (B w).support = Γ w ∧ ∀ y : ℝ, y ∈ Γ w ↔
      ∃ᶠ j in atTop, inside (physical X T b k w) T b (4*M) y j := by
  have budget' (u : ℝ) (pu : 0 < u) (su : u < 1) (j : ℕ) :=
    budget (T*u^j) (by positivity)
      (mul_le_of_le_one_right ht.le (pow_le_one₀ pu.le su.le))
  have exactBox := boundary_iff_returns X k ht hb sb pm (budget' b hb sb)
    est closed hits
  have p : (0:ℝ) < 1/2 := by norm_num
  have s : (1/2:ℝ) < 1 := by norm_num
  have tail (a l r c : ℚ) (al : (a:ℝ) < l) (lr : (l:ℝ) < r) (rc : (r:ℝ) < c) :
      Nonempty (Cutoff P (cuts F ht p s) Γ B T (1/2) (Ioo (l:ℝ) r) (Ioo (a:ℝ) c)) := by
    obtain ⟨u,au,ul⟩ := exists_between al
    obtain ⟨v,rv,vc⟩ := exists_between rc
    exact physical_cutoff X k ht p s (budget' _ p s) au vc B _ D W H pos
      halfHits (meas u v)
      (finite u v (ul.trans (lr.trans rv))) (vague u l r v ul lr rv)
      e small ef (fun i n w y _ => off i n w y)
  obtain ⟨δ,pδ,lower⟩ := hits.lower
  have smallHits : Detection P (cuts F ht hb sb) (marked (physical X T b k) T b M) T b
      (fun O => {w | (Γ w ∩ O).Nonempty}) := by
    refine ⟨hits.pre,⟨δ,pδ,fun j x => ?_⟩,hits.mono⟩
    filter_upwards [lower j x] with w hw
    rintro ⟨lo,up⟩
    have le : M ≤ 4*(4*M) := by linarith
    exact hw ⟨(inv_anti₀ pm le).trans lo,up.trans le⟩
  obtain ⟨_,_,support⟩ := support_eq ht hb sb p est closed smallHits mass tail
  filter_upwards [support,exactBox] with w hw box
  exact ⟨hw.1,box⟩

#print axioms physical_support
end Unified.Theory15
