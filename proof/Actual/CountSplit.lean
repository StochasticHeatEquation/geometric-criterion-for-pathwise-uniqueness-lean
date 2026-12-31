import Actual.Partition
open Filter Set MeasureTheory Unified Unified.Mild SHEClosed.Joint SHEClosed.Conditional
open scoped NNReal ENNReal Topology BoundedContinuousFunction RealInnerProductSpace
noncomputable section
namespace SHEClosed.Actual.Tight
open SheTheorem Stable Limit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {v : Paths.Field Ω} {k T : ℕ} {μ : FiniteMeasure ℝ} {a γ : ℝ} {δ : Index}
open ProbabilityTheory PathSpace
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def weightSum (w : ι → ℝ) (s : ι → Bool) := ∑ i, if s i then w i else 0

omit [DecidableEq ι] in
theorem cyl_disjoint (A : ι → NoiseSet) (δ : Index) (hk : 0 < k) : Pairwise (fun s t =>
    Disjoint (cyl δ hk (piece A s)).carrier (cyl δ hk (piece A t)).carrier) :=
  fun _ _ h => disjoint_left.mpr fun _ hx hy =>
    disjoint_left.mp (disjoint_piece A h) hx.1 hy.1

theorem cyl_split (A : ι → NoiseSet) (δ : Index) (hk : 0 < k) (ν : Measure Point)
    (hf : ∀ s, ν (cyl δ hk (piece A s)).carrier ≠ ∞) (i : ι) :
    ν.real (cyl δ hk (A i)).carrier =
      ∑ s : ι → Bool, if s i then ν.real (cyl δ hk (piece A s)).carrier else 0 := by
  refine split_size ν _ (cyl_disjoint A δ hk) (fun s => (cyl δ hk (piece A s)).measurable)
    hf _ _ ?_
  intro x
  constructor
  · intro hx
    obtain ⟨s,hs⟩ := has_piece A i hx.1
    exact ⟨s,(hs.2 i).mp hx.1,hs,hx.2⟩
  rintro ⟨s,hi,hs⟩
  exact ⟨(hs.1.2 i).mpr hi,hs.2⟩

variable [IsProbabilityMeasure P] (D : MarkedPRM δ P F) (hk : 0 < k)

theorem compensate_split (A : ι → NoiseSet) (i : ι) :
    ∀ᵐ ω ∂P, D.compensated (cyl δ hk (A i)) ω =
      ∑ s : ι → Bool, if s i then D.compensated (cyl δ hk (piece A s)) ω else 0 := by
  filter_upwards [D.version (cyl δ hk (A i)),
    ae_all_iff.mpr fun s => D.version (cyl δ hk (piece A s))] with ω h h'
  have he := cyl_split A δ hk (D.N ω) (fun s => by rw [h' s];simp) i
  simp only [measureReal_def,h,h',ENNReal.toReal_natCast] at he
  rw [MarkedPRM.compensated,he,cyl_split A δ hk (intensity δ)
    (fun _ => (cyl _ _ _).finite) i,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s _ => by cases s i <;> simp [MarkedPRM.compensated]

def readBlock (A : ArrayR) (p : Block) : ℝ := A (address p.val.1 p.val.2)

theorem linear_split (p : ι → Block) (w : ι → ℝ) :
    (fun ω => ∑ i, w i * readBlock (Limit.raw D (atomic δ hk) ω) (p i)) =ᵐ[P]
      (fun ω => ∑ s : ι → Bool, weightSum w s * (1/(k:ℝ)) *
        D.compensated (cyl δ hk (piece (band ∘ p) s)) ω) := by
  filter_upwards [ae_all_iff.mpr fun i => atom_count D hk (p i),
    ae_all_iff.mpr (compensate_split D hk (band ∘ p))] with ω h h'
  have he (i) : readBlock (Limit.raw D (atomic δ hk) ω) (p i) =
      1/(k:ℝ) * D.compensated (cyl δ hk ((band ∘ p) i)) ω := h i
  simp only [he,h',weightSum,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
    by cases s i <;> simp [mul_assoc]

end SHEClosed.Actual.Tight
