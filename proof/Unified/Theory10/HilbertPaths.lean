import Unified.Theory10.Hilbert

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal RealInnerProductSpace
noncomputable section
namespace Unified.Theory10
open Unified.Stable Unified.Tail
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F)
    {T : ℝ≥0} {U : Set ℝ} (hu : MeasurableSet U) (hb : Bornology.IsBounded U)
    {M : ℝ} (hm : 0 < M)
    {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (b : HilbertBasis ι ℝ E) {H : ℝ≥0 → Ω → ℝ → E}
    {K J : ℝ≥0 → Ω → E}

def vectorDrift (a : Index) (t : ℝ≥0) (U : Set ℝ) (M : ℝ) (H : ℝ≥0 → Ω → ℝ → E) (ω : Ω) :=
  (∫ z in Ioi M, z ∂marks a) • ∫ p in Ioc 0 t ×ˢ U, vecTest H ω p ∂timeSpace

omit [CompleteSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem read_jump {V : Set ℝ} (hv : V ⊆ Ioi 0) (hk : Jump b D H 0 T (bandSet U V) K)
    (i : ι) : Compensated D (markPart T U V (coordTest b H i))
      (fun t ω => ⟪b i,K t ω⟫) := by
  rw [← slice_eq b H i T hv]
  exact hk.2.2 i

variable [F.IsComplete P] [F.IsRightContinuous]

include hu hb hm in
theorem retained_coords (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, MemLp (vecTest H ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U)))
    (hk : Jump b D H 0 T (bandSet U (Ioc 0 M)) K) (i : ι) (t : ℝ≥0) :
    let B := upperBand a T hu hb hm
    let g := coordTest b H i
    ∀ L : Localization a (capMeasure D B) F (markPart T U (Ioc 0 M) g),
      (fun ω => ⟪b i,K t ω⟫) =ᵐ[capMeasure D B] capLocal D B
        (part_pred hu measurableSet_Ioc (coord_pred b h i)) (part_retained hu hb hm a T g) L t := by
  intro B g L
  let R := (small_local hu hm (coord_pred b h i) (coord_square b hf i) a).some
  have hi := read_jump D b (show Ioc 0 M ⊆ Ioi 0 from fun _ hx => hx.1) hk i
  have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
  exact (hac.ae_eq (hi.isIntegral.localized_eq hi.predictable R t)).trans
    (arbitrary_switch D B hi.predictable (part_retained hu hb hm a T g) R L t)

variable [Countable ι]
omit [F.IsRightContinuous] in
include hu hb hm in
theorem vector_corrected (h : Pred F H)
    (hf : ∀ᵐ ω ∂P, MemLp (vecTest H ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U)))
    (hk : Jump b D H 0 T (bandSet U (Ioc 0 M)) K)
    (hj : Jump b D H 0 T (bandSet U (Ioi 0)) J) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, ω ∈ absent D (upperBand a t hu hb hm) →
      J t ω = K t ω - vectorDrift a t U M H ω := by
  have he (i : ι) := corrected_path D hu hb hm (coord_pred b h i) (coord_square b hf i)
    (read_jump D b (show Ioc 0 M ⊆ Ioi 0 from fun _ hx => hx.1) hk i) (read_jump D b Subset.rfl hj i).isIntegral
  filter_upwards [hf,ae_all_iff.mpr he] with ω hw he'
  intro t ht hn
  let := finite_box hb t
  have hi : Integrable (vecTest H ω) (timeSpace.restrict (Ioc 0 t ×ˢ U)) :=
    (hw.mono_measure (Measure.restrict_mono_set timeSpace (show Ioc 0 t ×ˢ U ⊆ Ioc 0 T ×ˢ U
      from fun _ hx => ⟨⟨hx.1.1,hx.1.2.trans ht⟩,hx.2⟩))).integrable one_le_two
  apply b.repr.injective
  ext i
  simp only [HilbertBasis.repr_apply_apply,inner_sub_right,vectorDrift,real_inner_smul_right,
    ← integral_inner hi]
  exact he' i t ht hn

include hu hb hm in
/-- Existence for both restrictions in the project's Hilbert jump convention.
The conditional integral is identified on each basis coordinate by
retained_coords, independently of the choice of conditional stops. -/
theorem hilbert_transfer (h : Pred F H) (hs : ∀ s ω y, y ∉ U → H s ω y = 0)
    (hf : ∀ᵐ ω ∂P, MemLp (vecTest H ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U))) :
    let B := upperBand a T hu hb hm
    (∃ J, Jump b D H 0 T (bandSet U (Ioi 0)) J) ∧
    ∃ K, Jump b D H 0 T (bandSet U (Ioc 0 M)) K ∧
      (∀ i, Nonempty (Localization a (capMeasure D B) F (markPart T U (Ioc 0 M) (coordTest b H i)))) ∧
      (∀ i t, ∀ L : Localization a (capMeasure D B) F (markPart T U (Ioc 0 M) (coordTest b H i)),
        (fun ω => ⟪b i,K t ω⟫) =ᵐ[capMeasure D B] capLocal D B
          (part_pred hu measurableSet_Ioc (coord_pred b h i))
          (part_retained hu hb hm a T (coordTest b H i)) L t) ∧
      ∀ J, Jump b D H 0 T (bandSet U (Ioi 0)) J →
        (∀ᵐ ω ∂capMeasure D B, ∀ t ≤ T, J t ω = K t ω - vectorDrift a t U M H ω) ∧
        (∀ᵐ ω ∂P, ∀ t ≤ T, (t : WithTop ℝ≥0) < firstMark D hu hb hm ω →
          J t ω = K t ω - vectorDrift a t U M H ω) := by
  intro B
  have hc := jump_clock hu hb a hs hf
  have hv (V : Set ℝ) (hV : MeasurableSet V) : MeasurableSet (bandSet U V) :=
    measurable_snd (hu.prod hV)
  obtain ⟨K,hk⟩ := jump_exists b D h (hv (Ioc 0 M) measurableSet_Ioc) hc
  refine ⟨jump_exists b D h (hv (Ioi 0) measurableSet_Ioi) hc,K,hk,
    (fun i => ⟨capStops D B (small_local hu hm (coord_pred b h i) (coord_square b hf i) a).some⟩),
    retained_coords D hu hb hm b h hf hk,?_⟩
  intro J hj
  have he := vector_corrected D hu hb hm b h hf hk hj
  constructor
  · have hac := Measure.absolutelyContinuous_of_le_smul (cap_le D B)
    have hw : ∀ᵐ ω ∂capMeasure D B, ω ∈ absent D B := ae_cond_mem (μ := P) (absent_meas D B)
    filter_upwards [hw,hac.ae_le he] with ω hn he'
    intro t ht
    exact he' t ht (measure_mono_null (show (upperBand a t hu hb hm).carrier ⊆ B.carrier
      from fun p hp => ⟨⟨hp.1.1,hp.1.2.trans ht⟩,hp.2⟩) hn)
  filter_upwards [he] with ω hw
  exact fun t ht ht' => hw t ht (no_mark_of_lt D hu hb hm ht')

include hu hb hm in
/-- Two different tests need only agree in space-time under the smaller-cap
conditional law. Neither terminal variable is assumed to be a pointwise
representative of a space-time equivalence class. -/
theorem hilbert_terminal {R : ℝ} (hr : M ≤ R) {G : ℝ≥0 → Ω → ℝ → E}
    (h : Pred F H) (k : Pred F G)
    (hf : ∀ᵐ ω ∂P, MemLp (vecTest H ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U)))
    (kg : ∀ᵐ ω ∂P, MemLp (vecTest G ω) 2 (timeSpace.restrict (Ioc 0 T ×ˢ U)))
    (hi : Jump b D H 0 T (bandSet U (Ioc 0 M)) K)
    (hj : Jump b D G 0 T (bandSet U (Ioc 0 R)) J)
    {X Y A : Ω → E}
    (hx : ∀ᵐ ω ∂P, X ω = A ω + K T ω - vectorDrift a T U M H ω)
    (hy : ∀ᵐ ω ∂P, Y ω = A ω + J T ω - vectorDrift a T U R G ω)
    (he : ∀ᵐ ω ∂capMeasure D (upperBand a T hu hb hm),
      vecTest H ω =ᵐ[timeSpace.restrict (Ioc 0 T ×ˢ U)] vecTest G ω) :
    X =ᵐ[capMeasure D (upperBand a T hu hb hm)] Y := by
  let := finite_box hb T
  have hc (i : ι) : (fun ω => ⟪b i,X ω⟫) =ᵐ[capMeasure D (upperBand a T hu hb hm)]
      (fun ω => ⟪b i,Y ω⟫) := by
    refine terminal_agreement D hu hb hm (coord_pred b h i) (coord_square b hf i)
      (coord_pred b k i) (coord_square b kg i) hr
      (read_jump D b (show Ioc 0 M ⊆ Ioi 0 from fun _ e => e.1) hi i)
      (read_jump D b (show Ioc 0 R ⊆ Ioi 0 from fun _ e => e.1) hj i)
      (A := fun ω => ⟪b i,A ω⟫) ?_ ?_ ?_
    · filter_upwards [hx,hf] with ω hw hs
      simp only [hw,inner_sub_right,inner_add_right,vectorDrift,real_inner_smul_right,
        ← integral_inner (hs.integrable one_le_two),tailDrift,coordTest]
    · filter_upwards [hy,kg] with ω hw hs
      simp only [hw,inner_sub_right,inner_add_right,vectorDrift,real_inner_smul_right,
        ← integral_inner (hs.integrable one_le_two),tailDrift,coordTest]
    filter_upwards [he] with ω hw
    filter_upwards [hw] with p hp using congrArg (fun v : E => ⟪b i,v⟫) hp
  filter_upwards [ae_all_iff.mpr hc] with ω hw
  apply b.repr.injective
  ext i
  rw [HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply]
  exact hw i

end Unified.Theory10
#print axioms Unified.Theory10.hilbert_transfer
