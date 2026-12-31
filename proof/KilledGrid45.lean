import Mathlib.Probability.Martingale.Upcrossing
import Mathlib.Probability.Martingale.OptionalStopping
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory10.Window.Grid45
set_option maxHeartbeats 1000000

variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} {X : ℝ≥0 → Ω → ℝ} {a b : ℝ}

/-- A finite number of ordered observations in an arbitrary time set.
The strict final time is useful for taking either one-sided limit. -/
def crosses (E : Set ℝ≥0) (z : ℝ≥0 → ℝ) (a b : ℝ) : ℕ → ℝ≥0 → Prop
  | 0, _ => True
  | n+1, t => ∃ p ∈ E, ∃ q ∈ E, p < q ∧ q < t ∧ z p < a ∧ b < z q ∧
      crosses E z a b n p

theorem mono_cross {E G : Set ℝ≥0} {z : ℝ≥0 → ℝ} (h : E ⊆ G)
    {n : ℕ} {t : ℝ≥0} (hc : crosses E z a b n t) : crosses G z a b n t := by
  induction n generalizing t with
  | zero => trivial
  | succ n ih =>
    obtain ⟨p,hp,q,hq,h1,h2,h3,h4,k⟩ := hc
    exact ⟨p,h hp,q,h hq,h1,h2,h3,h4,ih k⟩

def finiteTimes (d : ℕ → ℝ≥0) (k : ℕ) := (Finset.range k).image d

theorem finite_mono (d : ℕ → ℝ≥0) {k j : ℕ} (h : k ≤ j) :
    (finiteTimes d k : Set ℝ≥0) ⊆ finiteTimes d j :=
  Finset.coe_subset.mpr (Finset.image_mono d (Finset.range_mono h))

theorem finite_cross {d : ℕ → ℝ≥0} {z : ℝ≥0 → ℝ} {n : ℕ} {t : ℝ≥0}
    (hc : crosses (range d) z a b n t) : ∃ k, crosses (finiteTimes d k) z a b n t := by
  induction n generalizing t with
  | zero => exact ⟨0,trivial⟩
  | succ n ih =>
    obtain ⟨_,⟨i,rfl⟩,_,⟨j,rfl⟩,h1,h2,h3,h4,hc⟩ := hc
    obtain ⟨k,hk⟩ := ih hc
    exact ⟨i+j+k+1,d i,Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr (by omega),rfl⟩,
      d j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr (by omega),rfl⟩,h1,h2,h3,h4,
      mono_cross (finite_mono d (by omega)) hk⟩

theorem grid (E : Finset ℝ≥0) :
    ∃ (g : ℕ → ℝ≥0) (N : ℕ), Monotone g ∧ g 0 = 0 ∧
      ∀ x ∈ E, ∃ i < N, g i = x := by
  let S := insert (0:ℝ≥0) E
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨0,Finset.mem_insert_self ..⟩
  let k := fun n : ℕ => (⟨min n (S.card - 1),by omega⟩ : Fin S.card)
  let g := fun n : ℕ => if n = 0 then (0:ℝ≥0) else S.orderEmbOfFin rfl (k (n-1))
  refine ⟨g,S.card+1,?_,by simp [g],?_⟩
  · intro i j hij
    by_cases hi : i = 0
    · simp [g,hi]
    have hj : j ≠ 0 := by omega
    simp only [g,ite_eq_right hi,ite_eq_right hj]
    apply (S.orderEmbOfFin rfl).monotone
    exact min_le_min_right _ (Nat.sub_le_sub_right hij 1)
  intro x hx
  have hh : x ∈ Set.range (S.orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem hx
  obtain ⟨i,hi⟩ := hh
  have he : k i.val = i := Fin.ext (min_eq_left (by omega))
  exact ⟨i.val+1,by omega,by simpa [g,he] using hi⟩

def subFiltration (F : Filtration ℝ≥0 m) {g : ℕ → ℝ≥0} (hg : Monotone g) :
    Filtration ℕ m := ⟨fun n => F (g n),fun _ _ h => F.mono (hg h),fun _ => F.le _⟩

omit [IsProbabilityMeasure P] in
theorem restrict_sub (h : Supermartingale X F P) {g : ℕ → ℝ≥0} (hg : Monotone g) :
    Submartingale (fun n ω => -X (g n) ω) (subFiltration F hg) P := by
  have hs : Supermartingale (fun n => X (g n)) (subFiltration F hg) P :=
    ⟨fun _ => h.stronglyAdapted _,fun {_ _} e => h.condExp_ae_le (hg e),fun _ => h.integrable _⟩
  exact hs.neg

/-- An outer measure argument. No measurability of the event involving
arbitrary finite sublists is necessary. -/
theorem tail_zero {B : Set Ω} {G : ℕ → ℕ → Set Ω} {C : ℝ} (hc : 0 ≤ C)
    (hsub : ∀ n, B ⊆ ⋃ k, G n k)
    (hm : ∀ n, Monotone (G n))
    (h : ∀ n k, ∃ Y : Ω → ℝ, Integrable Y P ∧ (∀ ω, 0 ≤ Y ω) ∧
      (∫ ω, Y ω ∂P) ≤ C ∧ ∀ ω ∈ G n k, (n:ℝ) ≤ Y ω) : P B = 0 := by
  by_contra hn
  have hb : 0 < P.real B := ENNReal.toReal_pos hn (measure_ne_top _ _)
  obtain ⟨n,hN⟩ := exists_nat_gt (C / P.real B)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (div_nonneg hc hb.le) hN
  have he : P B ≤ ENNReal.ofReal (C / n) := by
    refine (measure_mono (hsub n)).trans ?_
    rw [(hm n).measure_iUnion]
    apply iSup_le
    intro k
    obtain ⟨Y,hY,hy,hi,hs⟩ := h n k
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hc hp.le)).mpr
    apply (le_div_iff₀' hp).mpr
    exact (mul_le_mul_of_nonneg_left
      (measureReal_mono (μ := P) (show G n k ⊆ {ω | (n:ℝ) ≤ Y ω} from fun ω hw => hs ω hw))
      hp.le).trans ((mul_meas_ge_le_integral_of_nonneg (ae_of_all _ hy) hY n).trans hi)
  have h' : P.real B ≤ C / n :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (div_nonneg hc hp.le)).mp he
  exact (not_lt_of_ge ((le_div_iff₀' hp).mp h')) ((div_lt_iff₀ hb).mp hN)

omit m in
theorem grid_cross {E : Finset ℝ≥0} {z : ℝ≥0 → Ω → ℝ} {ω : Ω} {g : ℕ → ℝ≥0} {N n : ℕ}
    (hg : Monotone g) (hE : ∀ x ∈ E, ∃ i < N, g i = x) (hab : a < b)
    {t : ℝ≥0} (hc : crosses E (fun t => z t ω) a b n t) {M : ℕ}
    (hb : ∀ i < N, g i < t → i < M) :
    n ≤ upcrossingsBefore a b (fun i => z (g i)) M ω := by
  induction n generalizing t M with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨p,hp,q,hq,h1,h2,h3,h4,hh⟩ := hc
    obtain ⟨i,hi,ei⟩ := hE _ hp
    obtain ⟨j,hj,ej⟩ := hE _ hq
    have hij : i < j := lt_of_not_ge fun h => h1.not_ge (by simpa [ei,ej] using hg h)
    have hprev := ih hh (M := i) (fun k _ h => lt_of_not_ge fun e =>
      h.not_ge (by simpa [ei] using hg e))
    have hnext := upcrossingsBefore_lt_of_exists_upcrossing
      (f := fun k => z (g k)) (ω := ω) hab (le_refl i)
      (by simpa only [ei] using h3) hij.le (by simpa only [ej] using h4)
    exact (Nat.succ_le_of_lt (hprev.trans_lt hnext)).trans
      (upcrossingsBefore_mono (f := fun k => z (g k)) hab
        (show j+1 ≤ M from hb j hj (by rw [ej]; exact h2)) ω)

theorem ae_bounded (h : Supermartingale X F P) (hn : ∀ s ω, 0 ≤ X s ω)
    (d : ℕ → ℝ≥0) :
    ∀ᵐ ω ∂P, ∃ n : ℕ, ∀ t ∈ range d, X t ω < n := by
  let G := fun n k : ℕ => {ω | ∃ t ∈ finiteTimes d k, (n:ℝ) ≤ X t ω}
  rw [ae_iff]
  apply tail_zero (G := G) (C := ∫ ω, X 0 ω ∂P) (integral_nonneg (hn 0))
  · intro n ω hω
    change ¬ ∃ k : ℕ, ∀ t ∈ range d, X t ω < k at hω
    push Not at hω
    obtain ⟨_,⟨j,rfl⟩,hj⟩ := hω n
    exact mem_iUnion.mpr ⟨j+1,d j,Finset.mem_image.mpr ⟨j,Finset.mem_range.mpr
      (Nat.lt_succ_self j),rfl⟩,hj⟩
  · intro n i j hij ω hω
    obtain ⟨x,hx,hx'⟩ := hω
    exact ⟨x,finite_mono d hij hx,hx'⟩
  intro n k
  obtain ⟨g,N,hg,hg0,hE⟩ := grid (finiteTimes d k)
  let f := fun i ω => -X (g i) ω
  have hs : Submartingale f (subFiltration F hg) P := restrict_sub h hg
  let τ := fun ω => (((f · ω).hittingBtwn (Iic (-(n:ℝ))) 0 N : ℕ) : WithTop ℕ)
  have ht : IsStoppingTime (subFiltration F hg) τ :=
    hs.stronglyAdapted.adapted.isStoppingTime_hittingBtwn measurableSet_Iic
  have hle : ∀ ω, τ ω ≤ N := fun ω => WithTop.coe_le_coe.mpr ((f · ω).hittingBtwn_le _ _ _)
  have he := hs.expected_stoppedValue_mono (isStoppingTime_const _ (0:ℕ)) ht
    (fun _ => WithTop.coe_le_coe.mpr (Nat.zero_le _)) hle
  refine ⟨fun ω => -stoppedValue f τ ω,(hs.integrable_stoppedValue ht hle).neg,?_,?_,?_⟩
  · intro ω
    exact neg_nonneg.mpr (neg_nonpos.mpr (hn _ _))
  · rw [integral_neg]
    change (∫ ω, -X (g 0) ω ∂P) ≤ ∫ ω, stoppedValue f τ ω ∂P at he
    rw [hg0,integral_neg] at he
    linarith
  intro ω hw
  obtain ⟨x,hx,hx'⟩ := hw
  obtain ⟨i,hi,ei⟩ := hE x hx
  apply le_neg.mpr
  refine stoppedValue_hittingBtwn_mem (u := f) (n := 0) (m := N) (ω := ω)
    (s := Iic (-(n:ℝ))) ?_
  exact ⟨i,⟨Nat.zero_le _,hi.le⟩,by simpa [f,ei] using hx'⟩

theorem ae_cross (h : Supermartingale X F P) (hn : ∀ s ω, 0 ≤ X s ω)
    (d : ℕ → ℝ≥0) (hab : a < b) :
    ∀ᵐ ω ∂P, ¬ ∀ n, ∃ t, crosses (range d) (fun s => -X s ω) a b n t := by
  let G := fun n k : ℕ => {ω | ∃ t, crosses (finiteTimes d k) (fun s => -X s ω) a b n t}
  rw [ae_iff]
  apply tail_zero (G := G) (C := |a| / (b-a)) (div_nonneg (abs_nonneg _) (sub_pos.mpr hab).le)
  · intro n ω hw
    obtain ⟨t,hc⟩ := not_not.mp hw n
    obtain ⟨k,hk⟩ := finite_cross hc
    exact mem_iUnion.mpr ⟨k,t,hk⟩
  · intro n i j hij ω hw
    obtain ⟨t,hc⟩ := hw
    exact ⟨t,mono_cross (finite_mono d hij) hc⟩
  intro n k
  obtain ⟨g,N,hg,_,hE⟩ := grid (finiteTimes d k)
  let f := fun i ω => -X (g i) ω
  have hs : Submartingale f (subFiltration F hg) P := restrict_sub h hg
  refine ⟨fun ω => (upcrossingsBefore a b f N ω : ℝ),
    hs.stronglyAdapted.integrable_upcrossingsBefore hab,fun _ => by positivity,?_,?_⟩
  · apply (le_div_iff₀' (sub_pos.mpr hab)).mpr
    refine (hs.mul_integral_upcrossingsBefore_le_integral_pos_part a b N).trans ?_
    have hle : ∀ ω, (f N ω - a)⁺ ≤ |a| := by
      intro ω
      change max (-X (g N) ω - a) 0 ≤ |a|
      exact max_le (by linarith [hn (g N) ω,neg_le_abs a]) (abs_nonneg _)
    simpa only [integral_const,probReal_univ,one_smul] using
      (integral_mono_of_nonneg (ae_of_all P fun ω => posPart_nonneg (f N ω - a))
        (integrable_const |a|) (ae_of_all _ hle))
  intro ω hw
  obtain ⟨t,hc⟩ := hw
  exact Nat.cast_le.mpr (grid_cross (z := fun t ω => -X t ω) (ω := ω) hg hE hab hc (M := N) fun _ i _ => i)

end Unified.Theory10.Window.Grid45
