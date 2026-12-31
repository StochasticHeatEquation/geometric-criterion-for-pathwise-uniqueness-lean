import Unified.Theory08.AtomicAccessTests

open MeasureTheory ProbabilityTheory Set SheTheorem
open scoped NNReal ENNReal ContDiff
noncomputable section
namespace Unified.Theory08
open Local17.Physical Theory03.Forward ZoomHeat

open AtomicAccess
universe v

/-- One physical target and a single preimage neighbourhood are chosen
before L. Only the lower access probability may depend on the box.
No bound on a zero event or on gap occupancy enters this construction. -/
theorem atomic_physical_access_budget {K : Law} {α γ k c C D R : ℝ}
    (actual : actualLaw.{v} K α γ) (hk : k = powerIndex α γ) (hk0 : 0 < k)
    (hg : γ < 1) (hc : 0 < c) (_hC : 0 ≤ C) (hD : 0 ≤ D) (_hR : 0 < R)
    (access : ∀ b ∈ Ioo (0:ℝ) (1/16), zoomAccess K k b) (m : ℕ) (hm : 1 ≤ m) :
    ∃ (x l u : Fin m → ℝ) (ρ : ℝ) (η : FM) (b : ℝ) (O : Set FM),
      Local18.PairSites x l u ρ ∧ η.toMeasure = ∑ i, Measure.dirac (x i) ∧
      η ≠ 0 ∧ b ∈ Ioo (0:ℝ) (1/16) ∧
      (∀ i j, ∀ y ∈ gapWindow (l i) (u i) R b j, ∀ a, ρ/2 ≤ |x a-y|) ∧
      (∑ i, (C * Real.exp (-c * (HeatStart.evolve η b (x i) / b^k) ^ (1-γ)) +
          ∑ j, D * b^(-k-1/2) * gapPair η b (gapWindow (l i) (u i) R b j)) < 1/4) ∧
      MeasurableSet O ∧ η ∈ O ∧
      (∀ ξ ∈ O, (∀ i, 0 < HeatStart.evolve ξ b (x i)) ∧
        ∑ i, (C * Real.exp (-c * (HeatStart.evolve ξ b (x i) / b^k) ^ (1-γ)) +
          ∑ j, D * b^(-k-1/2) * gapPair ξ b (gapWindow (l i) (u i) R b j)) < 1/2) ∧
      let P := K (1-b).toNNReal
      let Q := K b.toNNReal
      IsMarkovKernel P ∧ IsMarkovKernel Q ∧
      ∀ L : ℝ, 0 < L → (lateBox L).Nonempty →
        (∀ μ ∈ lateBox L, IsProbabilityMeasure (P μ)) ∧
        (∀ μ ∈ lateBox L, K 1 μ = (P μ).bind Q) ∧
        ∃ p : ℝ, 0 < p ∧ ∀ μ ∈ lateBox L, p ≤ (P μ).real O := by
  subst k
  let k := powerIndex α γ
  have : Nonempty (Fin m) := ⟨⟨0,hm⟩⟩
  obtain ⟨x,l,u,ρ,sites⟩ := Local18.finite_pair_sites m
  obtain ⟨η,hat,hne⟩ := target x
  have dist : ∀ i, ∀ z ∈ Ioo (l i) (u i), ∀ a, ρ ≤ |x a-z| :=
    fun i z hz => sites.distance i z (Ioo_subset_Icc_self hz)
  obtain ⟨b,hb,_,far,small⟩ :=
    (atomic_gap_decay (x := x) hat sites.radius sites.endpoints dist hk0 hg hc C hD R).2.2
  obtain ⟨g,δ,hd,_,test,mo,mem,cost⟩ :=
    local_tests (x := x) (l := l) (u := u) (R := R) (k := k) (c := c) (C := C) (D := D)
      hat hne hb.1 hg small
  let π : State := ⟨focus b k 0 η, Local17.Rescale.focusNonzero hb.1 k 0 hne⟩
  let O := focus b k 0 ⁻¹' neighborhood g π δ
  refine ⟨x,l,u,ρ,η,b,O,sites,hat,hne,hb,far,small,mo,mem,cost,?_⟩
  have mk := atStart.markov (actual_states actual).1
  refine ⟨mk _,mk _,?_⟩
  intro L hL ne
  obtain ⟨_,_,_,prob,step,p,hp,reach,_⟩ :=
    physical_pair_access actual hb (access b hb) hL ne hne g
      (fun a => (test a).1) (fun a => (test a).2) hd
  exact ⟨prob,step,p,hp,reach⟩

end Unified.Theory08
