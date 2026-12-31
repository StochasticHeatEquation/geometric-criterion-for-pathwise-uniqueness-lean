import Unified.DotTakeover.OccupationActualLag
import Unified.DotTakeover.OccupationMatrix
import Unified.DotTakeover.OccupationRealFirst
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter SheTheorem Unified Unified.Local16 Finset
open scoped ENNReal NNReal Topology
namespace Unified.DotTakeover.Occupation
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable

theorem piMass_mono_real {Ω : Type*} (X Y : Paths.Process Ω) (t : ℝ≥0) {B A : Set ℝ}
    (hBA : B⊆A) (w : Ω) : (piMass X Y t B w).toReal ≤ (piMass X Y t A w).toReal := by
  apply ENNReal.toReal_mono ((piMass_le_one X Y t A w).trans_lt ENNReal.one_lt_top).ne
  unfold piMass
  dsimp
  have h : (gapState X Y t w).toMeasure B ≤ (gapState X Y t w).toMeasure A := measure_mono hBA
  gcongr

section
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} [F.IsComplete P] {X Y : Paths.Process Ω}
    {m0 : ℝ} {T : ℝ≥0} [IsProbabilityMeasure (Bias.law P (ratio X Y m0) T)]
    (hx : Adapted F X) (hy : Adapted F Y)
    (ho : ∀ᵐ w ∂P, ∀ t, (Y t w).toMeasure ≤ (X t w).toMeasure)

include hx hy ho in
theorem grid_bound (J : ℕ) (hJ : 0 < J) (v : ℕ → ℝ≥0) (hv : Monotone v)
    (G H : ℕ → Set Ω) (hG : ∀ j, MeasurableSet[F (v j)] (G j))
    (hH : ∀ j, MeasurableSet[F (v j)] (H j)) {B A : Set ℝ}
    (hB : MeasurableSet B) (hA : MeasurableSet A) (hBA : B⊆A)
    {a η Δ C R e : ℝ} (ha : 1 ≤ a) (hη : 0 < η) (hΔ : Δ=η^(1/a))
    (hC : 0 ≤ C) (hR : 0 ≤ R) (he : 0 ≤ e)
    (hLag : ∀ j l, j<l → l<J →
      let Q := Bias.law P (ratio X Y m0) T
      (∫ w in firstSlice (fun i => G i∩H i) j∩G l, (piMass X Y (v l) B w).toReal ∂Q) ≤
        C*(η*((↑(l-j):ℝ)*Δ)^(-a))*(∫ w in firstSlice (fun i => G i∩H i) j,
          (piMass X Y (v j) A w).toReal ∂Q)+R*Q.real (firstSlice (fun i => G i∩H i) j)+e) :
    let Q := Bias.law P (ratio X Y m0) T
    let S := fun l w => (piMass X Y (v l) B w).toReal
    let W := fun l w => (piMass X Y (v l) A w).toReal
    (∫ w, postHitReal J (fun i => G i∩H i) G S w ∂Q) ≤
      (1+C*(1+Real.log J))*(∫ w, firstWeightReal J (fun i => G i∩H i) W w ∂Q)+J*R+(J:ℝ)^2*e := by
  intro Q S W
  let I := fun i => G i∩H i
  have hI : ∀ j, MeasurableSet[F (v j)] (I j) := fun j => (hG j).inter (hH j)
  have hFil : ∀ j, MeasurableSet[F (v j)] (firstSlice I j) := firstSlice_meas hv hI
  have hF' : ∀ j, MeasurableSet (firstSlice I j) := fun j => F.le (v j) _ (hFil j)
  have hG' : ∀ j, MeasurableSet (G j) := fun j => F.le (v j) _ (hG j)
  have iS : ∀ j, Integrable (S j) Q := fun j => pi_integrable hx hy ho (m0:=m0) (T:=T) (v j) hB
  have iW : ∀ j, Integrable (W j) Q := fun j => pi_integrable hx hy ho (m0:=m0) (T:=T) (v j) hA
  rw [postHitReal_integral J I G S hF' hG' iS,firstWeightReal_integral J I W hF' iW]
  apply occupation_triangular hJ (fun j l => ∫ w in firstSlice I j∩G l, S l w ∂Q)
    (fun j => ∫ w in firstSlice I j, W j w ∂Q)
    (fun j => Q.real (firstSlice I j)) ha hη hΔ hC hR he
  · exact fun j _ => integral_nonneg fun _ => ENNReal.toReal_nonneg
  · exact fun _ _ => measureReal_nonneg
  · exact firstSlice_prob_sum J I hF'
  · intro j hj
    have h1 : (∫ w in firstSlice I j∩G j, S j w ∂Q) ≤ ∫ w in firstSlice I j, S j w ∂Q :=
      setIntegral_mono_set (iS j).integrableOn (ae_of_all _ fun _ => ENNReal.toReal_nonneg)
        (ae_of_all _ fun _ h => h.1)
    have h2 : (∫ w in firstSlice I j, S j w ∂Q) ≤ ∫ w in firstSlice I j, W j w ∂Q := integral_mono_ae (iS j).integrableOn (iW j).integrableOn
      (ae_of_all _ fun w => piMass_mono_real X Y (v j) hBA w)
    exact h1.trans h2
  · exact hLag

end
end Unified.DotTakeover.Occupation
#print axioms Unified.DotTakeover.Occupation.grid_bound

