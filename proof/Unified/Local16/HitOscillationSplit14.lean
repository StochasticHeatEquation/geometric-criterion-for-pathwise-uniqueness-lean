import Unified.Local16.HitOscillationTail14
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
namespace SHEG14.FirstHit
open Unified Unified.Local16
variable {Ω : Type*} [m : MeasurableSpace Ω] {P Q : Measure Ω} {F : Filtration ℝ≥0 m}
    [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {X Y : Paths.Process Ω} {n : ℕ} {v : Fin n → ℝ≥0} {H : Fin n → Set Ω}
    {T U : ℝ≥0} {d η ζ : ℝ} {B : Set ℝ}

def goodMass (X Y : Paths.Process Ω) (v : ℝ≥0) (η : ℝ) : Set Ω :=
  {ω | massDifference X Y ω v ≤ η}

def badHit (X Y : Paths.Process Ω) (v : Fin n → ℝ≥0) (H : Fin n → Set Ω) (η : ℝ) : Set Ω :=
  ⋃ i, first H i \ goodMass X Y (v i) η

def highGood (X Y : Paths.Process Ω) (v : Fin n → ℝ≥0) (H : Fin n → Set Ω)
    (T : ℝ≥0) (d η ζ : ℝ) (B : Set ℝ) (i : Fin n) : Set Ω :=
  ((first H i ∩ goodMass X Y (v i) η) ∩ (low X T B ζ)ᶜ) \ oscGrid (ratio X Y d) v T

theorem goodMass_meas (hx : Adapted F X) (hy : Adapted F Y) (s : ℝ≥0) :
    MeasurableSet[F s] (goodMass X Y s η) := by
  have h := (RegularizedBounds.mass_adapted hx s).measurable.sub
    (RegularizedBounds.mass_adapted hy s).measurable
  exact measurableSet_le h measurable_const

theorem badHit_subset (hv : ∀ i, v i ≤ U) :
    badHit X Y v H η ⊆ {ω | ∃ t ≤ U, η < massDifference X Y ω t} := by
  intro ω hw
  obtain ⟨i,hi⟩ := mem_iUnion.mp hw
  exact ⟨v i,hv i,lt_of_not_ge hi.2⟩

theorem hit_cover :
    hit H ⊆ oscGrid (ratio X Y d) v T ∪ (hit H ∩ low X T B ζ) ∪
      badHit X Y v H η ∪ ⋃ i, highGood X Y v H T d η ζ B i := by
  intro ω hw
  have hi' : ω ∈ ⋃ i, first H i := by rwa [first_union]
  obtain ⟨i,hi⟩ := mem_iUnion.mp hi'
  by_cases hO : ω ∈ oscGrid (ratio X Y d) v T
  · exact Or.inl (Or.inl (Or.inl hO))
  by_cases hl : ω ∈ low X T B ζ
  · exact Or.inl (Or.inl (Or.inr ⟨hw,hl⟩))
  by_cases hg : ω ∈ goodMass X Y (v i) η
  · exact Or.inr (mem_iUnion.mpr ⟨i,⟨⟨⟨hi,hg⟩,hl⟩,hO⟩⟩)
  · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨i,hi,hg⟩))

theorem highGood_measure (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hm : Martingale (ratio X Y d) F P)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T) (hT : T ≤ U) (hB : MeasurableSet B)
    {p : ℝ≥0∞} (hp : p ≠ ∞)
    (htail : ∀ i, ∀ A : Set Ω, MeasurableSet[F (v i)] A →
        A ⊆ first H i ∩ goodMass X Y (v i) η →
        P (A ∩ (low X T B ζ)ᶜ) ≤ p * P A) :
    let Q := Bias.law P (ratio X Y d) U
    Q (⋃ i, highGood X Y v H T d η ζ B i) ≤ (2*p)*Q (hit H) := by
  let Q := Bias.law P (ratio X Y d) U
  have hO := oscGrid_meas hm hvt
  have hE : MeasurableSet[F T] (low X T B ζ)ᶜ := (low_meas hx hB).compl
  have hfirst (i : Fin n) : MeasurableSet[F (v i)] (first H i) := first_meas hv hH i
  have hcut (i : Fin n) :
      Q (highGood X Y v H T d η ζ B i) ≤ (2*p)*Q (first H i ∩ goodMass X Y (v i) η) := by
    exact high_event_bias hm (ratio_nonneg ho hd) (hvt i) hT
      ((hfirst i).inter (goodMass_meas hx hy (v i))) hE hO
      (fun ω hw => le_of_not_gt (fun h => hw (mem_iUnion.mpr ⟨i,h⟩))) hp (htail i)
  change _ ≤ _
  refine (measure_iUnion_le _).trans ?_
  rw [tsum_fintype]
  refine (Finset.sum_le_sum (fun i _ => hcut i)).trans ?_
  rw [← Finset.mul_sum]
  apply mul_le_mul_right
  have he : ∑ i, Q (first H i) = Q (hit H) := by
    simpa only [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter] using
      (first_integral Q (fun i => F.le _ _ (hfirst i)) (fun _ => (1:ℝ≥0∞))).symm
  rw [← he]
  exact Finset.sum_le_sum fun i _ => measure_mono inter_subset_left

theorem integral_cover_four {A O L G J : Set Ω} {f : Ω → ℝ≥0∞}
    (hcover : A ⊆ O∪L∪G∪J) (hbound : ∀ ω, f ω ≤ 1) :
    (∫⁻ ω in A, f ω ∂Q) ≤
      ((∫⁻ ω in O, f ω ∂Q)+(∫⁻ ω in L, f ω ∂Q))+Q G+Q J := by
  have hle (S : Set Ω) : (∫⁻ ω in S, f ω ∂Q) ≤ Q S := by
    refine (lintegral_mono hbound).trans_eq ?_
    rw [lintegral_const,one_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  calc
    _ ≤ ∫⁻ ω in O∪L∪G∪J, f ω ∂Q := lintegral_mono' (Measure.restrict_mono hcover le_rfl) le_rfl
    _ ≤ ((∫⁻ ω in O∪L, f ω ∂Q)+(∫⁻ ω in G, f ω ∂Q))+(∫⁻ ω in J, f ω ∂Q) :=
      (lintegral_union_le _ _ _).trans (add_le_add_left (lintegral_union_le _ _ _) _)
    _ ≤ (((∫⁻ ω in O, f ω ∂Q)+(∫⁻ ω in L, f ω ∂Q))+Q G)+Q J :=
      add_le_add (add_le_add (lintegral_union_le _ _ _) (hle G)) (hle J)

theorem hit_terminal_split (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ ω ∂P, ∀ t, (Y t ω : Measure ℝ) ≤ (X t ω : Measure ℝ))
    (hd : 0 < d) (hm : Martingale (ratio X Y d) F P)
    (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i))
    (hvt : ∀ i, v i ≤ T) (hT : T ≤ U) (hB : MeasurableSet B)
    {p : ℝ≥0∞} (hp : p ≠ ∞)
    {lowCost lowErr badErr : ℝ≥0∞}
    (hLow : let Q := Bias.law P (ratio X Y d) U
      (∫⁻ ω in hit H ∩ low X T B ζ, normalized X Y T (testOne B) ω ∂Q) ≤
        lowCost * Q (hit H) + lowErr)
    (hBad : Bias.law P (ratio X Y d) U {ω | ∃ t ≤ U, η < massDifference X Y ω t} ≤ badErr)
    (htail : ∀ i, ∀ A : Set Ω, MeasurableSet[F (v i)] A →
        A ⊆ first H i ∩ goodMass X Y (v i) η →
        P (A ∩ (low X T B ζ)ᶜ) ≤ p * P A) :
    let Q := Bias.law P (ratio X Y d) U
    (∫⁻ ω in hit H, normalized X Y T (testOne B) ω ∂Q) ≤
      (∫⁻ ω in oscGrid (ratio X Y d) v T, normalized X Y T (testOne B) ω ∂Q) +
        lowCost * Q (hit H) + lowErr + badErr + (2*p)*Q (hit H) := by
  let Q := Bias.law P (ratio X Y d) U
  let f := normalized X Y T (testOne B)
  let O := oscGrid (ratio X Y d) v T
  let L := hit H ∩ low X T B ζ
  let G := badHit X Y v H η
  let J := ⋃ i, highGood X Y v H T d η ζ B i
  have hcover : hit H ⊆ O∪L∪G∪J := hit_cover (X:=X) (Y:=Y) (v:=v) (T:=T)
    (d:=d) (η:=η) (ζ:=ζ) (B:=B) (H:=H)
  have hbad : Q G ≤ badErr := (measure_mono (badHit_subset (X:=X) (Y:=Y) (η:=η)
    (v:=v) (H:=H) (fun i => (hvt i).trans hT))).trans hBad
  have hj : Q J ≤ (2*p)*Q (hit H) := highGood_measure hx hy ho hd hm hv hH hvt hT hB hp htail
  have hf : ∀ ω, f ω ≤ 1 := fun ω => norm_one_le X Y T B hB ω
  have hs := integral_cover_four (Q:=Q) (f:=f) hcover hf
  change _ ≤ _
  calc
    _ ≤ ((∫⁻ ω in O, f ω ∂Q)+(∫⁻ ω in L, f ω ∂Q))+Q G+Q J := hs
    _ ≤ (((∫⁻ ω in O, f ω ∂Q)+(lowCost*Q (hit H)+lowErr))+badErr)+(2*p)*Q (hit H) :=
      add_le_add (add_le_add (add_le_add_right hLow _) hbad) hj
    _ = _ := by ac_rfl

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.highGood_measure
#print axioms SHEG14.FirstHit.hit_terminal_split
