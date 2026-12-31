import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! finite-grid-error-proof and sampling-error-diagonal-proof. Index 0 means
    the paper's index 1. A member can have its own space of starts and data.
    Use A = univ for Gaussian noise. -/
noncomputable section
namespace G23.Sampling
open Set Filter Topology
universe u w

structure Profile where
  Θ : Type u
  k : ℝ
  s : ℝ
  s_pos : 0 < s
  c : ℝ
  c_pos : 0 < c
  M : ℝ
  M_nonneg : 0 ≤ M
  eligible : ℝ → Set ℝ → Θ → ℝ → Prop
  error : ℝ → Set ℝ → Θ → ℝ → ℝ
  small : ∀ ζ : ℝ, 0 < ζ → ∃ η R : ℝ, 0 < η ∧ 0 < R ∧
    ∀ ξ A θ y, 0 < ξ → ξ ≤ η → Icc (-R) R ⊆ A →
      |y| ≤ M → eligible ξ A θ y → |error ξ A θ y| ≤ ζ

/-- The Gaussian hypothesis has no radius condition and uses the whole line.
    Starts outside this regime are not eligible for this profile. -/
def gaussian (Θ : Type u) (k s c M : ℝ) (hs : 0 < s) (hc : 0 < c) (hm : 0 ≤ M)
    (allowed : ℝ → Θ → ℝ → Prop) (err : ℝ → Θ → ℝ → ℝ)
    (small : ∀ ζ : ℝ, 0 < ζ → ∃ η : ℝ, 0 < η ∧
      ∀ ξ θ y, 0 < ξ → ξ ≤ η → |y| ≤ M → allowed ξ θ y → |err ξ θ y| ≤ ζ) :
    Profile.{u} where
  Θ := Θ
  k := k
  s := s
  s_pos := hs
  c := c
  c_pos := hc
  M := M
  M_nonneg := hm
  eligible ξ A θ y := A = Set.univ ∧ allowed ξ θ y
  error ξ _ θ y := err ξ θ y
  small ζ hz := by
    obtain ⟨η,hη,h⟩ := small ζ hz
    exact ⟨η,1,hη,zero_lt_one,fun ξ _ θ y a b _ d ok => h ξ θ y a b d ok.2⟩

def zoom (s y : ℝ) (A : Set ℝ) : Set ℝ :=
  {z | y + Real.sqrt s * z ∈ A}

def Profile.original (q : Profile) (ξ : ℝ) (A : Set ℝ) (θ : q.Θ) (y : ℝ) :=
  q.c * q.error (ξ / q.s ^ q.k) (zoom q.s y A) θ y

def Within (δ R ξ : ℝ) (A : Set ℝ) := 0 < ξ ∧ ξ ≤ δ ∧ Icc (-R) R ⊆ A

theorem Within.weaken {δ R ξ δ' R' : ℝ} {A : Set ℝ}
    (h : Within δ R ξ A) (d : δ ≤ δ') (r : R' ≤ R) : Within δ' R' ξ A :=
  ⟨h.1,h.2.1.trans d,(Icc_subset_Icc (neg_le_neg r) r).trans h.2.2⟩

def Uniform (xs : List Profile.{u}) (ξ : ℝ) (A : Set ℝ) (m ε : ℝ) : Prop :=
  ∀ q ∈ xs, ∀ θ : q.Θ, ∀ y, |y| ≤ q.M →
    q.eligible (ξ / q.s ^ q.k) (zoom q.s y A) θ y →
      |q.original ξ A θ y| ≤ ε*m

theorem zoom_contains {s M y R : ℝ} {A : Set ℝ}
    (hy : |y| ≤ M)
    (ha : Icc (-(M+Real.sqrt s*R)) (M+Real.sqrt s*R) ⊆ A) :
    Icc (-R) R ⊆ zoom s y A := by
  intro z hz
  change y + Real.sqrt s * z ∈ A
  apply ha
  apply abs_le.mp
  calc
    |y + Real.sqrt s * z| ≤ |y| + |Real.sqrt s * z| := abs_add_le _ _
    _ ≤ M + Real.sqrt s * R := by
      rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
      exact add_le_add hy (mul_le_mul_of_nonneg_left (abs_le.mpr hz) (Real.sqrt_nonneg _))

@[simp] theorem zoom_univ (s y : ℝ) : zoom s y Set.univ = Set.univ := by
  ext z
  simp [zoom]

theorem one_profile (q : Profile.{u}) {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ ∀ ξ A m, Within δ R ξ A → d ≤ m →
      Uniform [q] ξ A m ε := by
  have hc := q.c_pos
  have hs := q.s_pos
  have hk : 0 < q.s ^ q.k := Real.rpow_pos_of_pos hs _
  obtain ⟨η,r,hη,hr,small⟩ := q.small (ε*d/q.c) (div_pos (mul_pos he hd) hc)
  refine ⟨η*q.s^q.k,q.M+Real.sqrt q.s*r,mul_pos hη hk,
    add_pos_of_nonneg_of_pos q.M_nonneg (mul_pos (Real.sqrt_pos.2 hs) hr),?_⟩
  intro ξ A m hw hm q' hq
  have eq : q' = q := List.mem_singleton.mp hq
  subst q'
  intro θ y hy ok
  have b := small (ξ/q.s^q.k) (zoom q.s y A) θ y
    (div_pos hw.1 hk) ((div_le_iff₀ hk).mpr hw.2.1) (zoom_contains hy hw.2.2) hy ok
  rw [Profile.original,abs_mul,abs_of_pos hc,mul_comm]
  exact ((le_div_iff₀ hc).mp b).trans (mul_le_mul_of_nonneg_left hm he.le)

theorem finite_grid_error (xs : List Profile.{u}) {d ε : ℝ} (hd : 0 < d) (he : 0 < ε) :
    ∃ δ R : ℝ, 0 < δ ∧ 0 < R ∧ ∀ ξ A m, Within δ R ξ A → d ≤ m →
      Uniform xs ξ A m ε := by
  induction xs with
  | nil => exact ⟨1,1,zero_lt_one,zero_lt_one,by simp [Uniform]⟩
  | cons q xs ih =>
    obtain ⟨δ,R,hδ,hR,b⟩ := one_profile q hd he
    obtain ⟨δ',R',hδ',_,bs⟩ := ih
    refine ⟨min δ δ',max R R',lt_min hδ hδ',hR.trans_le (le_max_left _ _),?_⟩
    intro ξ A m hw hm q' hq
    rcases List.mem_cons.mp hq with rfl|ht
    · exact b ξ A m (hw.weaken (min_le_left _ _) (le_max_left _ _)) hm _ List.mem_cons_self
    · exact bs ξ A m (hw.weaken (min_le_right _ _) (le_max_right _ _)) hm q' ht

structure ChoiceData (Ω : ℕ → Type w) where
  ξ : ∀ n, Ω n → ℝ
  active : ∀ n, Ω n → Set ℝ
  mass : ∀ n, Ω n → ℝ
  d : ℕ → ℝ
  pos : ∀ n, 0 < d n
  lower : ∀ n a, d n ≤ mass n a
  rich : ∀ n δ R, 0 < δ → 0 < R → ∃ a : Ω n, Within δ R (ξ n a) (active n a)

def rate (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem sampling_error_diagonal (L : ℕ → List Profile.{u}) {Ω : ℕ → Type w}
    (C : ChoiceData Ω) :
    ∃ a : ∀ n, Ω n,
      (∀ n, Within (rate n) ((n : ℝ)+1) (C.ξ n (a n)) (C.active n (a n))) ∧
      ∀ p, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
        ∀ q ∈ L p, ∀ θ : q.Θ, ∀ y, |y| ≤ q.M →
          q.eligible (C.ξ n (a n) / q.s ^ q.k) (zoom q.s y (C.active n (a n))) θ y →
          |q.original (C.ξ n (a n)) (C.active n (a n)) θ y / C.mass n (a n)| < ε := by
  let prefixLists := fun n => (List.range (n+1)).flatMap L
  have step (n : ℕ) : ∃ a : Ω n,
      Within (rate n) ((n : ℝ)+1) (C.ξ n a) (C.active n a) ∧
      Uniform (prefixLists n) (C.ξ n a) (C.active n a) (C.mass n a) (rate n) := by
    have he : 0 < rate n := by unfold rate; positivity
    obtain ⟨δ,R,hδ,hR,good⟩ := finite_grid_error (prefixLists n) (C.pos n) he
    obtain ⟨a,h⟩ := C.rich n (min δ (rate n)) (max R ((n:ℝ)+1))
      (lt_min hδ he) (hR.trans_le (le_max_left _ _))
    exact ⟨a,h.weaken (min_le_right _ _) (le_max_right _ _),
      good _ _ _ (h.weaken (min_le_left _ _) (le_max_left _ _)) (C.lower n a)⟩
  choose a bound all using step
  refine ⟨a,bound,?_⟩
  intro p ε he
  have hlim : Tendsto rate atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  filter_upwards [eventually_ge_atTop p,hlim.eventually (gt_mem_nhds he)] with n hn hε
  intro q hq θ y hy ok
  have member : q ∈ prefixLists n :=
    List.mem_flatMap.mpr ⟨p,List.mem_range.mpr (by omega),hq⟩
  have hm := (C.pos n).trans_le (C.lower n (a n))
  rw [abs_div,abs_of_pos hm]
  exact ((div_le_iff₀ hm).mpr (all n q member θ y hy ok)).trans_lt hε

#print axioms zoom_contains
#print axioms one_profile
#print axioms finite_grid_error
#print axioms sampling_error_diagonal
end G23.Sampling
