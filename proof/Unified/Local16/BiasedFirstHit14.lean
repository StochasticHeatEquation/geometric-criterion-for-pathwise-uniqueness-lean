import Unified.Local16.Normalized
import Unified.Local16.TailTest
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal BigOperators
namespace SHEG14.FirstHit
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} {F : Filtration ℝ≥0 m}
    {n : ℕ} {v : Fin n → ℝ≥0} {H : Fin n → Set Ω}

/-- The original first-hit event; the miss contributes nothing. -/
def first (H : Fin n → Set Ω) (i : Fin n) : Set Ω :=
  H i \ ⋃ j : {j // j < i}, H j.1

def hit (H : Fin n → Set Ω) : Set Ω := ⋃ i, H i

theorem first_meas (hv : Monotone v) (hH : ∀ i, MeasurableSet[F (v i)] (H i)) (i : Fin n) :
    MeasurableSet[F (v i)] (first H i) := by
  exact (hH i).diff (MeasurableSet.iUnion fun j => F.mono (hv j.2.le) _ (hH j))

theorem first_disjoint (H : Fin n → Set Ω) : Pairwise (fun i j => Disjoint (first H i) (first H j)) := by
  intro i j hij
  apply disjoint_left.mpr
  intro ω hi hj
  rcases lt_or_gt_of_ne hij with h|h
  · exact hj.2 (mem_iUnion.mpr ⟨⟨i,h⟩,hi.1⟩)
  · exact hi.2 (mem_iUnion.mpr ⟨⟨j,h⟩,hj.1⟩)

theorem first_union (H : Fin n → Set Ω) : (⋃ i, first H i) = hit H := by
  classical
  ext ω
  constructor
  · intro hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    exact mem_iUnion.mpr ⟨i,hi.1⟩
  · intro hw
    obtain ⟨i,hi⟩ := mem_iUnion.mp hw
    let S := Finset.univ.filter (fun j => ω ∈ H j)
    have hs : S.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ i,hi⟩⟩
    let j := S.min' hs
    have hj : j ∈ S := Finset.min'_mem S hs
    refine mem_iUnion.mpr ⟨j,(Finset.mem_filter.mp hj).2,?_⟩
    intro he
    obtain ⟨k,hk⟩ := mem_iUnion.mp he
    exact (Finset.min'_le S k.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hk⟩)).not_gt k.2

theorem hit_meas (hH : ∀ i, MeasurableSet[F (v i)] (H i)) : MeasurableSet (hit H) :=
  MeasurableSet.iUnion fun i => F.le _ _ (hH i)

/-- Exact union partition for the integral against any measure, including the biased law. -/
theorem first_integral (μ : Measure Ω) (hH : ∀ i, MeasurableSet (first H i))
    (g : Ω → ℝ≥0∞) :
    ∫⁻ ω in hit H, g ω ∂μ = ∑ i, ∫⁻ ω in first H i, g ω ∂μ := by
  rw [← first_union,lintegral_iUnion hH (first_disjoint H),tsum_fintype]

theorem exp_difference_nonneg {x y ζ : ℝ} (hζ : 0 < ζ) (hxy : y ≤ x) :
    0 ≤ Real.exp (-y/ζ) - Real.exp (-x/ζ) := by
  apply sub_nonneg.mpr
  exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hxy) hζ.le)

theorem exp_low_mass {x y ζ : ℝ} (hζ : 0 < ζ) (hy : 0 ≤ y)
    (hyx : y ≤ x) (hx : x ≤ ζ) :
    x-y ≤ (Real.exp 1*ζ)*(Real.exp (-y/ζ)-Real.exp (-x/ζ)) := by
  have h1 : -1 ≤ -x/ζ := by apply (le_div_iff₀ hζ).mpr; linarith
  have hh : Real.exp (-1) ≤ Real.exp (-x/ζ) := Real.exp_le_exp.mpr h1
  have he : Real.exp (-y/ζ)-Real.exp (-x/ζ) =
      Real.exp (-x/ζ)*(Real.exp ((x-y)/ζ)-1) := by
    rw [mul_sub,mul_one,← Real.exp_add]
    congr 1
    ring
  have hp : 0 ≤ (x-y)/ζ := div_nonneg (sub_nonneg.mpr hyx) hζ.le
  have h2 : (x-y)/ζ ≤ Real.exp ((x-y)/ζ)-1 := by
    linarith [Real.add_one_le_exp ((x-y)/ζ)]
  have h3 : Real.exp (-1)*((x-y)/ζ) ≤ Real.exp (-y/ζ)-Real.exp (-x/ζ) := by
    rw [he]
    exact (mul_le_mul_of_nonneg_right hh hp).trans
      (mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _))
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (Real.exp_nonneg 1) hζ.le)
  have hEq : Real.exp 1*ζ*(Real.exp (-1)*((x-y)/ζ)) = x-y := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_ne_zero _),hζ.ne'] <;> ring
  rwa [hEq] at h4

end SHEG14.FirstHit
#print axioms SHEG14.FirstHit.first_meas
#print axioms SHEG14.FirstHit.first_union
#print axioms SHEG14.FirstHit.first_integral
#print axioms SHEG14.FirstHit.exp_low_mass
