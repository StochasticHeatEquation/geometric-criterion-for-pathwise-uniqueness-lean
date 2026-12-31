import Unified.Theory06.VagueExtension

noncomputable section
open Filter Topology Set
namespace Unified.Theory06.Vague

abbrev Part (L : ℝ) := ↥(level L)
def restrict (F : ℕ → State → ℝ) (L : ℝ) (n : ℕ) (a : Part L) := F n a

variable {X : ℝ → Type*} [∀ L, MetricSpace (X L)]
  {d : ∀ L, Part L → X L} {F : ℕ → State → ℝ} {f : State → ℝ} {C : ℝ}

def Extends (d : ∀ L, Part L → X L) (f : State → ℝ) (L : ℝ) (g : X L → ℝ) :=
  Continuous g ∧ ∀ a, g (d L a) = f a

def uniformExtensions (d : ∀ L, Part L → X L) (F : ℕ → State → ℝ) (f : State → ℝ) :=
  ∀ L, ∃ g : ℕ → X L → ℝ, ∃ l : X L → ℝ,
    (∀ n, Extends d (F n) L (g n)) ∧ Extends d f L l ∧ TendstoUniformly g l atTop

/-- The closure topologies need not be presented by one global metric. -/
theorem consistent (hd : ∀ L, DenseRange (d L)) {L R : ℝ} (h : L ≤ R)
    {i : X L → X R} (ci : Continuous i)
    (agree : ∀ a, i (d L a) = d R ⟨a.val,le_trans (show Y a.val ≤ L from a.property) h⟩)
    {g : X L → ℝ} {l : X R → ℝ} (a : Extends d f L g) (b : Extends d f R l)
    (x : X L) : g x = l (i x) := by
  obtain ⟨p,t⟩ := approx_dense (hd L) x
  apply tendsto_nhds_unique ((a.1.tendsto x).comp t)
  have e := (b.1.tendsto (i x)).comp ((ci.tendsto x).comp t)
  exact e.congr' (Eventually.of_forall fun n => by simp only [Function.comp_apply,agree,a.2,b.2])

theorem extend_uniform (hd : ∀ L, DenseRange (d L))
    (hu : ∀ L, modulus (d L) (restrict F L)) (t : OnLevels F f) :
    uniformExtensions d F f := by
  intro L
  obtain ⟨g,hg,e⟩ := extend_dense (hd L) (hu L)
  have h : modulus (d L) (fun _ a => f a) := by
    intro ε he
    obtain ⟨δ,hδ,m⟩ := hu L (ε/2) (half_pos he)
    refine ⟨δ,hδ,fun a b hab _ => lt_of_le_of_lt ?_ (half_lt_self he)⟩
    exact le_of_tendsto ((t.point a).dist (t.point b))
      (Eventually.of_forall fun n => (m a b hab n).le)
  obtain ⟨l,hl,el⟩ := extend_dense (hd L) h
  refine ⟨g,l 0,fun n => ⟨e.continuous n,hg n⟩,⟨el.continuous 0,hl 0⟩,
    Metric.tendstoUniformly_iff.mpr fun ε he => ?_⟩
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp (t L) (ε/2) (half_pos he)] with n hn x
  rw [Real.dist_eq]
  refine lt_of_le_of_lt (extension_bound (hd L) ((el.continuous 0).sub (e.continuous n))
    (B := ε/2) ?_ x) (half_lt_self he)
  intro a
  simpa only [Real.dist_eq,Pi.sub_apply,hg,hl,restrict] using (hn a a.property).le

theorem bounded_level (b : familyBound F C) (L : ℝ) (n : ℕ) (a : Part L) :
    |restrict F L n a| ≤ C * L^(1/4:ℝ) := by
  obtain ⟨z,r,u⟩ := b n
  exact (major z r u a).trans (mul_le_mul_of_nonneg_left (v_upper a.property)
    ((norm_nonneg r).trans u))

theorem select_levels [∀ L, CompactSpace (X L)] (hd : ∀ L, DenseRange (d L))
    (hu : ∀ L, modulus (d L) (restrict F L)) (b : familyBound F C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, OnLevels (F ∘ φ) f := by
  choose g hg c using fun k : ℕ => ascoli_dense (hd k) (hu k) (bounded_level b k)
  obtain ⟨φ,m,l,t⟩ := simultaneous (S := fun k : ℕ => X k) g c
  have pt (k : ℕ) (a : Part k) :
      Tendsto (fun n => F (φ n) a) atTop (𝓝 (l k (d k a))) := by
    refine Metric.tendsto_nhds.mpr fun ε he => ?_
    filter_upwards [Metric.tendstoUniformly_iff.mp (t k) ε he] with n hn
    have h := hn (d k a)
    rw [hg,dist_comm] at h
    exact h
  have conv (ν : State) : ∃ r, Tendsto (fun n => F (φ n) ν) atTop (𝓝 r) := by
    obtain ⟨k,hk⟩ := exists_nat_gt (Y ν)
    exact ⟨_,pt k ⟨ν,hk.le⟩⟩
  choose f hf using conv
  refine ⟨φ,m,f,fun L => Metric.tendstoUniformlyOn_iff.mpr fun ε he => ?_⟩
  obtain ⟨k,hk⟩ := exists_nat_gt L
  filter_upwards [Metric.tendstoUniformly_iff.mp (t k) ε he] with n hn ν hν
  let a : Part k := ⟨ν,le_trans (show Y ν ≤ L from hν) hk.le⟩
  have h := hn (d k a)
  rw [hg,← tendsto_nhds_unique (hf ν) (pt k a)] at h
  exact h

/-- Manuscript weighted-vague-compactness. The input spaces are the compact
metric vague closures, with d the maps from the dense finite-state parts. -/
theorem weighted_vague_compactness [∀ L, CompactSpace (X L)]
    (hd : ∀ L, DenseRange (d L)) (hu : ∀ L, modulus (d L) (restrict F L))
    (b : familyBound F C) (a : Tail F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ f, f 0 = 0 ∧ boundedV f ∧ normV f ≤ C ∧
      OnLevels (F ∘ φ) f ∧ uniformExtensions d (F ∘ φ) f ∧
      (∀ ε : ℝ, 0 < ε → ∀ᶠ L in atTop, outer L ε f) ∧
      Tendsto (fun n => normV (F (φ n) - f)) atTop (𝓝 0) := by
  obtain ⟨φ,m,l,t⟩ := select_levels hd hu b
  have u : ∀ L, modulus (d L) (restrict (F ∘ φ) L) := by
    intro L ε he
    obtain ⟨δ,hδ,h⟩ := hu L ε he
    exact ⟨δ,hδ,fun x y e n => h x y e (φ n)⟩
  have r : familyBound (F ∘ φ) C := fun n => b (φ n)
  obtain ⟨z,v,w⟩ := inherit_bound t r
  exact ⟨φ,m,l,z,v,w,t,extend_uniform hd u t,inherit_tail t (a.subseq φ),
    weighted_limit t (a.subseq φ) r⟩

end Unified.Theory06.Vague
