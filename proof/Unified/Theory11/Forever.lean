import Unified.Theory11.Peel
import Unified.Theory11.Record14
noncomputable section
open Set Filter MeasureTheory TopologicalSpace Unified.Stable
open scoped NNReal ENNReal Topology
namespace Unified.Theory11

variable {D : Finset ℤ} {P : Model D} {M : ℝ} {s t T u : ℝ≥0}
    {Ω : Type*} [m : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {F : Filtration ℝ≥0 m} {α : Index} {N : MarkedPRM α μ F} {X Y : Ω → Path D}
    {x y : Path D} {a b : Ω → State D} {τ r : Ω → ℝ≥0}
    {g f : Ω × Point → ℝ} {I J : ℝ≥0 → Ω → ℝ}


/-- All finite windows on the same original-clock path. -/
def Forever (P : Model D) (N : MarkedPRM α μ F) (τ : Ω → ℝ≥0)
    (a : Ω → State D) (X : Ω → Path D) := ∀ T : ℝ≥0, FullAfter P N τ T a X

lemma cadlag_local (h : ∀ n : ℕ, ∃ y : Path D, IsCadlag y ∧ EqOn x y (Iic (n:ℝ≥0))) :
    IsCadlag x := by
  constructor
  · intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    obtain ⟨y,hc,he⟩ := h n
    change Tendsto x (𝓝[>] t) (𝓝 (x t))
    rw [he (mem_Iic.mpr hn.le)]
    apply (hc.isRightContinuous _).tendsto.congr'
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hn)] with v hv using
      (he (mem_Iic.mpr (show v < n from hv).le)).symm
  · intro t
    obtain ⟨n,hn⟩ := exists_nat_gt t
    obtain ⟨y,hc,he⟩ := h n
    refine ⟨_,(hc.tendsto_nhdsLT_leftLim t).congr' ?_⟩
    filter_upwards [self_mem_nhdsWithin] with v hv using
      (he (mem_Iic.mpr ((show v < t from hv).trans hn).le)).symm

theorem full_transfer [F.IsComplete μ] [F.IsRightContinuous]
    (hx : FullAfter P N τ T a X) (hy : Regular F b Y) (hz : ∀ ω, Y ω (τ ω) = a ω)
    (he : ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Icc (τ ω) (τ ω+T))) : FullAfter P N τ T a Y := by
  refine ⟨hy.adapted,hy.paths,hz,pre_predictable hy.adapted hy.paths,?_⟩
  intro i
  obtain ⟨I,hi,_,_,hh⟩ := hx.equation i
  obtain ⟨J,_,hj,ha,hc,_⟩ := whole_integral hy N P one_pos i
  refine ⟨J,hj,ha,hc,?_⟩
  filter_upwards [he,hh,increment_agree hi hj] with ω hw hv hu t ht
  have hk := hu _ _ ht.1 (by
    intro q hq
    have he' := pre_piece (hx.paths ω) (hy.paths ω) (hw.mono Ico_subset_Icc_self)
      (show q.1 ∈ Ioc (τ ω) (τ ω+T) from ⟨hq.1,hq.2.trans ht.2⟩)
    simp only [whole,coarse,amp,he'])
  have hd : (∫ v in Ioc (τ ω) t, heat P (X ω v) i ∂clock) =
      ∫ v in Ioc (τ ω) t, heat P (Y ω v) i ∂clock := by
    apply setIntegral_congr_fun measurableSet_Ioc
    intro v h
    dsimp only
    rw [hw (show v ∈ Icc (τ ω) (τ ω+T) from ⟨h.1.le,h.2.trans ht.2⟩)]
  refine ⟨heat_int P i (hy.paths ω) _ _,?_⟩
  rw [← hw ht,← hk,← hd]
  exact (hv t ht).2

theorem forever_exists [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0))) (N : MarkedPRM α μ F)
    (P : Model D) (ha : Measurable[hτ.measurableSpace] a) : ∃ X, Forever P N τ a X := by
  classical
  have h (n : ℕ) : ∃ X, FullAfter P N τ n a X := by
    obtain ⟨X,_,hx,_⟩ := full_pair hτ (observations14 N) P n ha ha
    exact ⟨X,hx⟩
  choose Z hZ using h
  let G := {ω | ∀ n k : ℕ, n ≤ k → EqOn (Z n ω) (Z k ω) (Icc (τ ω) (τ ω+n))}
  have hg : ∀ᵐ ω ∂μ, ω ∈ G := by
    apply ae_all_iff.mpr
    intro n
    apply ae_all_iff.mpr
    intro k
    by_cases hk : n ≤ k
    · have hx := full_restrict (σ := τ) (U := n) (hZ k) (fun _ => le_rfl)
        (fun _ => add_le_add_right (Nat.cast_le.mpr hk) _)
      rw [funext (hZ k).start] at hx
      filter_upwards [full_unique hτ (observations14 N) (hZ n) hx] with ω hw using fun _ => hw
    exact ae_of_all μ fun _ he => (hk he).elim
  let X (ω : Ω) (v : ℝ≥0) := if ω ∈ G ∧ τ ω ≤ v then Z ⌈v⌉₊ ω v else Z 0 ω v
  have he (ω : Ω) (hw : ω ∈ G) (n : ℕ) (v : ℝ≥0) (hv : v ∈ Icc (τ ω) (τ ω+n)) :
      X ω v = Z n ω v := by
    rw [show X ω v = Z ⌈v⌉₊ ω v from ite_eq_left ⟨hw,hv.1⟩]
    rcases le_total ⌈v⌉₊ n with hn|hn
    · exact hw _ _ hn ⟨hv.1,(Nat.le_ceil v).trans le_add_self⟩
    exact (hw _ _ hn hv).symm
  have hz (ω) : X ω (τ ω) = a ω := by
    unfold X
    split <;> exact (hZ _).start ω
  have hc (ω) : IsCadlag (X ω) := by
    by_cases hw : ω ∈ G
    · apply cadlag_local
      intro n
      refine ⟨_,spliceAt_cadlag ((hZ 0).paths ω) ((hZ n).paths ω) τ,?_⟩
      intro v hv
      rw [spliceAt]
      split
      · next h => exact he ω hw n v ⟨h,(mem_Iic.mp hv).trans le_add_self⟩
      · next h => exact ite_eq_right (fun hh => h hh.2)
    simpa only [X,hw,false_and,ite_false] using (hZ 0).paths ω
  have had : Adapted F (fun t ω => X ω t) := by
    intro t B hB
    have hm := spliceAt_adapted hτ (hZ 0).adapted (hZ ⌈t⌉₊).adapted t
    apply Filtration.IsComplete.measurableSet_of_ae_eq (μ := μ) (hm hB)
    filter_upwards [hg] with ω hw
    simp only [mem_preimage,spliceAt,X,hw,true_and]
  refine ⟨X,fun T => ?_⟩
  obtain ⟨n,hn⟩ := exists_nat_ge T
  have hx := full_transfer (hZ n) (b := fun ω => X ω 0) ⟨had,hc,fun _ => rfl⟩ hz
    (hg.mono fun ω hw _ hv => (he ω hw n _ hv).symm)
  have hy := full_restrict (σ := τ) (U := T) hx (fun _ => le_rfl)
    (fun _ => add_le_add_right hn _)
  rwa [funext hz] at hy


theorem forever_order [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hx : Forever P N τ a X) (hy : Forever P N τ b Y) :
    ∀ᵐ ω ∂μ, a ω ≤ b ω → ∀ t ≥ τ ω, X ω t ≤ Y ω t ∧ (0 ≤ a ω → 0 ≤ X ω t) := by
  filter_upwards [ae_all_iff.mpr fun n : ℕ => full_order hτ (observations14 N) (hx n) (hy n)] with ω hw hab t ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hw n hab t ⟨ht,hn.trans le_add_self⟩

theorem forever_unique [F.IsComplete μ] [F.IsRightContinuous]
    (hτ : IsStoppingTime F (fun ω => (τ ω : WithTop ℝ≥0)))
    (hx : Forever P N τ a X) (hy : Forever P N τ a Y) :
    ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Ici (τ ω)) := by
  filter_upwards [forever_order hτ hx hy,forever_order hτ hy hx] with ω hu hv t ht
  exact le_antisymm (hu le_rfl t ht).1 (hv le_rfl t ht).1

/-- Original-time integrators are global. The single full-measure set is
valid for every pair s,t in the future of the initial stop. -/
theorem forever_increments [F.IsComplete μ] (hx : Forever P N τ a X) (i : ↥D) :
    ∃ I, Compensated N (whole P i X) I ∧ Adapted F I ∧
      (∀ ω, IsCadlag (fun t => I t ω)) ∧
      ∀ᵐ ω ∂μ, ∀ s t : ℝ≥0, τ ω ≤ s → s ≤ t →
        X ω t i = X ω s i + (∫ v in Ioc s t, heat P (X ω v) i ∂clock) + (I t ω - I s ω) := by
  obtain ⟨I,hi,ha,hc,_⟩ := (hx 0).equation i
  refine ⟨I,hi,ha,hc,?_⟩
  filter_upwards [ae_all_iff.mpr fun n : ℕ => heat_between (hx n) i hi] with ω hw s t hs ht
  obtain ⟨n,hn⟩ := exists_nat_ge t
  exact hw n s t hs ht (hn.trans le_add_self)

theorem forever_restrict [F.IsComplete μ] (hx : Forever P N τ a X)
    (hr : ∀ ω, τ ω ≤ r ω) : Forever P N r (fun ω => X ω (r ω)) X := by
  intro T
  refine ⟨(hx 0).adapted,(hx 0).paths,fun _ => rfl,(hx 0).pred,?_⟩
  intro i
  obtain ⟨I,hi,ha,hc,he⟩ := forever_increments hx i
  refine ⟨I,hi,ha,hc,?_⟩
  filter_upwards [he] with ω hw t ht
  exact ⟨heat_int P i ((hx 0).paths ω) _ _,hw _ _ (hr ω) ht.1⟩

theorem forever_restart [F.IsComplete μ] [F.IsRightContinuous]
    (hr : IsStoppingTime F (fun ω => (r ω : WithTop ℝ≥0)))
    (hx : Forever P N τ a X) (hs : ∀ ω, τ ω ≤ r ω) :
    ∃ Y, Forever P N r (fun ω => X ω (r ω)) Y ∧
      ∀ᵐ ω ∂μ, EqOn (X ω) (Y ω) (Ici (r ω)) := by
  have ha := sample_vector hr (hx 0).adapted (hx 0).paths
  obtain ⟨Y,hy⟩ := forever_exists hr N P ha
  exact ⟨Y,hy,forever_unique hr (forever_restrict hx hs) hy⟩


end Unified.Theory11
