import Unified.DotTakeover.Zoom.Physical

noncomputable section
open MeasureTheory Set Filter Unified
open Unified.Local17.Physical (FM focus powerIndex)
open Unified.Local17.Zoom
open Unified.Local16
open Unified.Local16.Strong (Fixed)
open scoped NNReal ENNReal
namespace Unified.DotTakeover.Zoom
universe v

def flag {Ω : Type*} (E : Set Ω) : Ω → ℝ := E.indicator (fun _ => (1:ℝ))

/-- A single integrable envelope. Subsets need no extra measurability to
    be charged. Every event whose conditional probability is read must
    separately be proved measurable. -/
def Cost {Ω : Type*} [m : MeasurableSpace Ω] (P : Measure Ω) (S : MeasurableSpace Ω)
    (E : Set Ω) (c : ℝ) : Prop :=
  ∃ W : Ω → ℝ, Integrable W P ∧
    ∀ᵐ z ∂P, 0 ≤ W z ∧ (z ∈ E → 1 ≤ W z) ∧ (P[W | S]) z ≤ c

section
variable {Ω : Type*} {S : MeasurableSpace Ω} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {A B E : Set Ω} {c d t q : ℝ}

omit [IsProbabilityMeasure P] in
theorem Cost.mono (h : Cost P S A c) (sub : B ⊆ A) (le : c ≤ d) : Cost P S B d := by
  obtain ⟨W,i,l⟩ := h
  refine ⟨W,i,?_⟩
  filter_upwards [l] with z hz using ⟨hz.1,fun e => hz.2.1 (sub e),hz.2.2.trans le⟩

omit [IsProbabilityMeasure P] in
theorem Cost.union (h : Cost P S A c) (g : Cost P S B d) : Cost P S (A ∪ B) (c+d) := by
  obtain ⟨W,i,l⟩ := h
  obtain ⟨V,j,r⟩ := g
  refine ⟨W+V,i.add j,?_⟩
  filter_upwards [l,r,condExp_add i j S] with z hz h'z e
  rw [e,Pi.add_apply,Pi.add_apply]
  refine ⟨add_nonneg hz.1 h'z.1,?_,add_le_add hz.2.2 h'z.2.2⟩
  rintro (a|b)
  · exact (hz.2.1 a).trans (le_add_of_nonneg_right h'z.1)
  · exact (h'z.2.1 b).trans (le_add_of_nonneg_left hz.1)

omit [IsProbabilityMeasure P] in
theorem markov {W : Ω → ℝ} (i : Integrable W P) (ht : 0 < t)
    (h : ∀ᵐ z ∂P, 0 ≤ W z ∧ (z ∈ A → t ≤ W z) ∧ (P[W | S]) z ≤ c) :
    Cost P S A (c/t) := by
  refine ⟨t⁻¹ • W,i.const_mul _,?_⟩
  filter_upwards [h,condExp_smul (μ:=P) t⁻¹ W S] with z hz e
  rw [e,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,
    ← div_eq_inv_mul,← div_eq_inv_mul]
  exact ⟨div_nonneg hz.1 ht.le,fun a => (one_le_div ht).mpr (hz.2.1 a),
    div_le_div_of_nonneg_right hz.2.2 ht.le⟩

omit [IsProbabilityMeasure P] in
/-- The last index pays c and the entire preceding interval pays
    c*r/(1-r), with r fixed independently of N. -/
theorem geometric_cost {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) (hc : 0 ≤ c)
    (E : ℕ → Set Ω) (N : ℕ)
    (h : ∀ i ≤ N, Cost P S (E i) (c*r^(N-i))) :
    Cost P S {z | ∃ i ≤ N, z ∈ E i} (c/(1-r)) := by
  induction N generalizing c with
  | zero =>
    have z : Cost P S (E 0) c := by simpa using h 0 le_rfl
    refine z.mono ?_ ((le_div_iff₀ (sub_pos.mpr hr')).mpr ?_)
    · rintro w ⟨i,hi,e⟩
      have eq : i = 0 := by omega
      simpa only [eq] using e
    · exact mul_le_of_le_one_right hc (sub_le_self _ hr)
  | succ n ih =>
    have last : Cost P S (E (n+1)) c := by simpa using h (n+1) le_rfl
    have prev := ih (c:=c*r) (mul_nonneg hc hr) (fun i hi => by
      have g := h i (by omega)
      rw [show n+1-i = n-i+1 by omega,pow_succ',← mul_assoc] at g
      exact g)
    refine (last.union prev).mono ?_ ?_
    · rintro w ⟨i,hi,e⟩
      rcases eq_or_lt_of_le hi with rfl|l
      · exact Or.inl e
      exact Or.inr ⟨i,Nat.le_of_lt_succ l,e⟩
    · have hp := sub_pos.mpr hr'
      field_simp; linarith

theorem read_cost (h : Cost P S A c) (mA : MeasurableSet A) :
    ∀ᵐ z ∂P, (P[flag A | S]) z ≤ c := by
  obtain ⟨W,i,l⟩ := h
  have ia : Integrable (flag A) P := (integrable_const _).indicator mA
  have sub : flag A ≤ᵐ[P] W := by
    filter_upwards [l] with z hz
    by_cases a : z ∈ A
    · rw [flag,indicator_of_mem a]
      exact hz.2.1 a
    rw [flag,indicator_of_notMem a]
    exact hz.1
  filter_upwards [l,condExp_mono (m:=S) ia i sub] with z hz g using g.trans hz.2.2

theorem local_cost (hs : S ≤ m) (hA : MeasurableSet[S] A) (hE : MeasurableSet E)
    (h : Cost P S (A ∩ E) c) :
    ∀ᵐ z ∂P.restrict A, (P[flag E | S]) z ≤ c := by
  have i : Integrable (flag E) P := (integrable_const _).indicator hE
  have eq : flag (A ∩ E) = A.indicator (flag E) := by
    funext z
    classical
    by_cases a : z ∈ A <;> simp [flag,Set.indicator,a]
  have co := read_cost h ((hs _ hA).inter hE)
  rw [eq] at co
  filter_upwards [ae_restrict_mem (hs _ hA),ae_restrict_of_ae co,
    ae_restrict_of_ae (condExp_indicator i hA)] with z hz g e
  rwa [e,indicator_of_mem hz] at g

theorem subtract_cost (ma : MeasurableSet A) (mb : MeasurableSet B)
    (h : Cost P S (A \ B) c) : ∀ᵐ z ∂P, (P[flag A | S]) z ≤ (P[flag B | S]) z + c := by
  obtain ⟨W,i,l⟩ := h
  have ia : Integrable (flag A) P := (integrable_const _).indicator ma
  have ib : Integrable (flag B) P := (integrable_const _).indicator mb
  have hle : flag A ≤ᵐ[P] flag B + W := by
    filter_upwards [l] with z hz
    have n : 0 ≤ flag B z := indicator_nonneg (fun _ _ => zero_le_one) _
    rw [Pi.add_apply]
    by_cases a : z ∈ A
    · rw [flag,indicator_of_mem a]
      by_cases b : z ∈ B
      · rw [flag,indicator_of_mem b]
        exact le_add_of_nonneg_right hz.1
      exact (hz.2.1 ⟨a,b⟩).trans (le_add_of_nonneg_left n)
    rw [flag,indicator_of_notMem a]
    exact add_nonneg n hz.1
  filter_upwards [condExp_mono (m:=S) ia (ib.add i) hle,condExp_add ib i S,l] with z g e hz
  rw [e,Pi.add_apply] at g
  exact g.trans (add_le_add le_rfl hz.2.2)

theorem prob_le_one (hs : S ≤ m) (mE : MeasurableSet E) :
    ∀ᵐ z ∂P, (P[flag E | S]) z ≤ 1 := by
  have hi : Integrable (flag E) P := (integrable_const _).indicator mE
  have h : flag E ≤ᵐ[P] (fun _ => (1:ℝ)) := by
    filter_upwards with z
    by_cases hz : z ∈ E <;> simp [flag,hz]
  have a := condExp_mono (m:=S) hi (integrable_const _) h
  rwa [condExp_const hs] at a

end

def c₀ (α j q : ℝ) := q*(1-j/2)/α

/-- Powered form of V8 short-backward-heat on original physical solutions.
    M is the q-th power of its uniform norm constant. The bound is
    simultaneous over the closed interval, including the final jump. -/
def ShortAt (α γ j q M : ℝ) : Prop :=
  ∀ {Ω : Type v} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsRightContinuous] [F.IsComplete P]
    {d : ClockRoot.Driver P F α} {μ : FM} {X : Paths.Process Ω} {u : Paths.Field Ω}
    (B : Fixed α), SchemePath d B.scheme γ μ X u →
    ∀ R : ℝ≥0, ∀ D δ y : ℝ, 0 < δ → δ ≤ 1 → 1 ≤ D-δ → D ≤ 128 →
      let a := fun z => HeatStart.evolve (X R z) D y
      ∃ W : Ω → ℝ, Integrable W P ∧ ∀ᵐ z ∂P, 0 ≤ W z ∧
        (P[W | F R]) z ≤ M*δ^(c₀ α j q) ∧
        ∀ v ∈ Icc (0:ℝ) δ,
          (|HeatStart.evolve (X (R+v.toNNReal) z) (D-v) y - a z| / (1+a z))^q ≤ W z

theorem powered {δ M e q : ℝ} (hd : 0 < δ) (hm : 0 ≤ M) (he : 0 ≤ e) (hq : 0 < q)
    {α j : ℝ} (_ha : 0 < α) (h : e^(1/q) ≤ M*δ^((1-j/2)/α)) :
    e ≤ M^q*δ^(c₀ α j q) := by
  have r := Real.rpow_le_rpow (by positivity) h hq.le
  rw [← Real.rpow_mul he,one_div,inv_mul_cancel₀ hq.ne',Real.rpow_one,
    Real.mul_rpow hm (by positivity),← Real.rpow_mul hd.le] at r
  rwa [show (1-j/2)/α*q = c₀ α j q by unfold c₀; ring] at r

theorem c₀_pos {α j q : ℝ} (ha : 0 < α) (hj : j < 2) (hq : 0 < q) :
    0 < c₀ α j q := div_pos (mul_pos hq (by linarith)) ha

theorem pow_exchange (b : ℝ) (hb : 0 ≤ b) (n : ℕ) (c : ℝ) :
    (b^n)^c = (b^c)^n := by
  rw [← Real.rpow_natCast_mul hb,mul_comm (n:ℝ),Real.rpow_mul_natCast hb]

theorem ancestor_ratio {b : ℝ} (hb : 0 < b) {n i : ℕ} (h : n ≤ i) :
    b^i/b^n = b^(i-n) := by
  rw [div_eq_iff (pow_pos hb n).ne', ← pow_add, Nat.sub_add_cancel h]

end Unified.DotTakeover.Zoom
