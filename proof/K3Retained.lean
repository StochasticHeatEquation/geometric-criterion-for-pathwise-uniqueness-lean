import K3Likelihood
import Unified.DotTakeover.Group13Band

noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open Unified.Stable Unified.Theory10 Unified.Shift Group13.Band
namespace SHEUnified.K3.Cut
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {a : Index} {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) (B : Window a)

theorem retained_all {ι : Type*} (A : ι → Window a)
    (hd : ∀ i, Disjoint B.carrier (A i).carrier) :
    (P[|absent D B]).map (profile D.count A) = P.map (profile D.count A) := by
  have hm : Measurable (profile D.count A) := measurable_pi_iff.mpr fun _ => D.measurable _
  have e : absent D B =ᵐ[P] quiet D B := by
    filter_upwards [D.version B] with ω hw
    change (D.N ω B.carrier = 0) ↔ (D.count B ω = 0)
    simp [hw]
  ext V hv
  have h : P (absent D B ∩ profile D.count A ⁻¹' V) =
      P (quiet D B ∩ profile D.count A ⁻¹' V) := by
    apply measure_congr
    filter_upwards [e] with ω hω
    exact and_congr_left fun _ => hω
  rw [Measure.map_apply hm hv,Measure.map_apply hm hv,cond_apply (absent_meas D B),h]
  have hq : P (quiet D B ∩ profile D.count A ⁻¹' V) =
      P (quiet D B) * P (profile D.count A ⁻¹' V) := band_factor D B A hd V hv
  rw [hq,← measure_congr e,← mul_assoc,ENNReal.inv_mul_cancel
    (absent_pos D B).ne' (measure_ne_top P _),one_mul]

theorem retained_count (A : Window a) (hd : Disjoint B.carrier A.carrier) :
    (P[|absent D B]).map (D.count A) = P.map (D.count A) := by
  have he := retained_all D B (fun _ : Unit => A) (fun _ => hd)
  have hm : Measurable (profile D.count (fun _ : Unit => A)) :=
    measurable_pi_iff.mpr fun _ => D.measurable A
  have hh := congrArg (Measure.map (fun f : Unit → ℕ => f ())) he
  erw [Measure.map_map (measurable_pi_apply ()) hm,
    Measure.map_map (measurable_pi_apply ()) hm] at hh
  exact hh

def kept (A : Window a) := A.take B.carrierᶜ B.measurable.compl

theorem outside (A : Window a) : Disjoint B.carrier (kept B A).carrier :=
  disjoint_left.mpr fun _ h h' => h'.2 h

theorem restricted_future (r : ℝ≥0) :
    Indep (F r) (futureCounts (fun A => D.count (kept B A)) r) (P[|absent D B]) := by
  rw [future_profile]
  apply (Indep_iff _ _ _).mpr
  intro E V he hv
  obtain ⟨U,hu,rfl⟩ := hv
  let A := fun i : after a r => kept B i.val
  have hm : Measurable (profile D.count A) := measurable_pi_iff.mpr fun _ => D.measurable _
  have hd : ∀ i, Disjoint B.carrier (A i).carrier := fun _ => outside B _
  have h := retained_all D B A hd
  have heq := congrArg (fun μ : Measure (after a r → ℕ) => μ U) h
  change (P[|absent D B]).map (profile D.count A) U = P.map (profile D.count A) U at heq
  rw [Measure.map_apply hm hu,Measure.map_apply hm hu] at heq
  change (P[|absent D B]) (E ∩ profile D.count A ⁻¹' U) =
    (P[|absent D B]) E * (P[|absent D B]) (profile D.count A ⁻¹' U)
  rw [heq]
  exact retained D B r A (fun i p hp => i.property p hp.1) hd he hu

def driver [IsProbabilityMeasure (P[|absent D B])] :
    Restricted a B.carrierᶜ (P[|absent D B]) F where
  band := B.measurable.compl
  N := D.N
  eval := D.eval
  count A := D.count (kept B A)
  measurable A := D.measurable _
  version A := (show P[|absent D B] ≪ P from cond_absolutelyContinuous).ae_le
    (D.version (kept B A))
  poisson A := (retained_count D B _ (outside B A)).trans (D.law (kept B A))
  disjoint n A hd := by
    let K := fun i => kept B (A i)
    have h : Pairwise (fun i j => Disjoint (K i).carrier (K j).carrier) :=
      fun _ _ hij => (hd hij).mono inter_subset_left inter_subset_left
    apply (iIndepFun_iff_map_fun_eq_pi_map
      (fun i => (D.measurable (K i)).aemeasurable)).mpr
    have he (i) : (P[|absent D B]).map (D.count (K i)) = P.map (D.count (K i)) :=
      retained_count D B _ (outside B _)
    simp only [he]
    rw [← (D.disjoint n K h).map_fun_eq_pi_map (fun i => (D.measurable (K i)).aemeasurable)]
    exact retained_all D B K (fun _ => outside B _)
  past t A ht := D.past t (kept B A) (fun p hp => ht p hp.1)
  future := restricted_future D B

theorem driver_exists :
    ∃ _h : IsProbabilityMeasure (P[|absent D B]),
      ∃ R : Restricted a B.carrierᶜ (P[|absent D B]) F, R.N = D.N := by
  letI : IsProbabilityMeasure (P[|absent D B]) := cond_isProbabilityMeasure (absent_pos D B).ne'
  exact ⟨inferInstance,driver D B,rfl⟩

#print axioms retained_all
#print axioms restricted_future
#print axioms driver_exists
end SHEUnified.K3.Cut