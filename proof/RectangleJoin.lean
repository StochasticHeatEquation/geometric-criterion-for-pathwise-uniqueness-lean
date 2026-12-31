import RectangleScores
open MeasureTheory Finset Group01.SuccessWeights
open scoped NNReal
noncomputable section
namespace RectangleScreen
variable {ι : Type*} [DecidableEq ι] {Ω : Type*} [m : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {b r a : ℝ} {N : ℕ}

set_option maxHeartbeats 700000
theorem weights (F : Filtration ℝ≥0 m) (S : Finset ι) (t : ι → ℝ≥0) (x : ι → ℝ)
    (ht : ∀ i, 1 ≤ (t i:ℝ)) (ht' : ∀ i, (t i:ℝ) ≤ 2)
    (hb : 0 < b) (hb' : b < 1) (hr : 0 < r) (hn : 1 ≤ N)
    {β c K : ℝ} (ha : 2*a < β) (hβ : β < 3-2*r) (hp : 0 ≤ β) (hk : 0 < K)
    (A : ι → ℕ → Set Ω) (hA : ∀ j, ∀ i ≤ N, MeasurableSet[F (clock b (t j) i)] (A j i))
    (hl : ∀ j, ∀ i < N, ∀ᵐ z ∂P.restrict (prefixEvent (A j) i),
      b^r ≤ prob P F b (t j) (A j) i z)
    (hmean : c ≤ ∑ i ∈ S, P.real (A i 0) * (b^N)^((3:ℝ)/2))
    (hgrid : let h := b^N
             let s := fun i => t i - h.toNNReal
             ∀ j ∈ S, (∑ i ∈ S, if s j ≤ s i then
               kernel t x h β i j * timeCost b r h (t i) (s j) else 0) ≤ K) :
    let h := b^N
    ∃ w : ι → Ω → ℝ, (∀ i, Measurable[F (t i-h.toNNReal)] (w i)) ∧
      (∀ i z, 0 ≤ w i z ∧ w i z ≤ h^a) ∧
      (∀ i z, 0 < w i z → z ∈ prefixEvent (A i) N) ∧
      c/2 ≤ (∫ z, ∑ i ∈ S, w i z ∂P) ∧
      ∀ z e R, √h ≤ R → R ≤ 2 →
        ∑ i ∈ S.filter (fun i => d t x e i ≤ R), w i z ≤ (2:ℝ)^β*(2*K)*R^β := by
  let h := b^N
  let s := fun i => t i - h.toNNReal
  have hh : 0 < h := pow_pos hb N
  have hbnd : a ≤ 3/2-r := by linarith
  have hsc := fun j => scores F (t j) (ht j) (ht' j) hb hb' hr hn hbnd (A j) (hA j) (hl j)
  choose X hm hx ho hi hc using hsc
  have ia (i) : Integrable (X i) P := (integrable_const (μ:=P) (h^a)).mono_nonneg
    ((hm i).mono (F.le (s i)) le_rfl).aestronglyMeasurable
    (.of_forall fun z => (hx i z).1) (.of_forall fun z => (hx i z).2)
  have hlow : c ≤ ∫ z, ∑ i ∈ S, X i z ∂P := by
    rw [integral_finsetSum S (fun i _ => ia i)]
    exact hmean.trans_eq (sum_congr rfl (fun i _ => (hi i).symm))
  have bgt := budget (P:=P) F S s (kernel t x h β) (fun i j => timeCost b r h (t i) (s j)) X hm hx
    (fun i j => Real.rpow_nonneg (le_max_of_le_left (Real.sqrt_nonneg _)) _)
    (fun i _ j _ h => hc i (s j) h) hgrid
  obtain ⟨w,wm,wb,we,wr⟩ := screen (P:=P) F S t x hh hp (show 0 < 2*K by positivity)
    X hm hx le_rfl (bgt.trans_eq (by ring))
  refine ⟨w,wm,fun i z => ⟨(wb i z).1,(wb i z).2.trans (hx i z).2⟩,
    fun i z h => ho i z (h.trans_le (wb i z).2),?_,wr⟩
  exact (div_le_div_of_nonneg_right hlow (by norm_num : (0:ℝ) ≤ 2)).trans we

#check weights
#print axioms weights
end RectangleScreen
