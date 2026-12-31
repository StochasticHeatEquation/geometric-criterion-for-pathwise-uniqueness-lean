import CMPhysicalRecord
import CMB106

/-! The unchanged future is the entire count/compensated array seen
by the actual B106 marked reader, not just its rational count component. -/
noncomputable section
open Set Filter MeasureTheory ProbabilityTheory Unified.Stable Group17.StableArray
open scoped NNReal ENNReal
namespace DotCM.Gate
open Classical
variable {a : Index} {c : ℝ}
open Unified Unified.Local16 G23.JointLaw
attribute [local instance] SHEUnified.R2B.weak_borel SHEUnified.R2B.weak_countable
  Strong.cad_standard
universe w
variable {Ω : Type w} [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {F : Filtration ℝ≥0 m} (D : MarkedPRM a P F) [F.IsComplete P] [F.IsRightContinuous] {h : ℝ≥0}

def later (a : Index) (t : ℝ≥0) (ν : Measure Point) (i : Address .all) :=
  (ν (shiftedWindow a t i).carrier).toReal

theorem later_meas (a : Index) (t : ℝ≥0) : Measurable (later a t) :=
  measurable_pi_iff.mpr fun i =>
    (Measure.measurable_coe (shiftedWindow a t i).measurable).ennreal_toReal

theorem later_codes (t : ℝ≥0) :
    ∃ b : (Address .all → ℝ) → Data .all, Measurable b ∧
      ∀ᵐ ω ∂P, futureArray D t ω = b (later a t (D.N ω)) := by
  let V := Shift.randomPRM D (τ:=fun _ => t) (Strong.at_stop F t)
  obtain ⟨b,mb,hb⟩ := recover_fullArray V .all
  refine ⟨b,mb,?_⟩
  filter_upwards [Strong.marked_record_shift D t,hb,
    ae_all_iff.mpr (fun i : Address .all => D.version (shiftedWindow a t i))] with ω h1 h2 h3
  have e : countArray V .all ω = later a t (D.N ω) := by
    have e' : countArray V .all ω = (futureArray D t ω).2 := congrArg Prod.snd h1
    rw [e']
    funext i
    simp [futureArray,later,h3]
  exact h1.symm.trans (h2.trans (congrArg b e))

theorem later_preserved (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) (ν : Measure Point) :
    later a (s+h) (physicalEdit a s hh x hc ν) = later a (s+h) ν := by
  funext i
  apply congrArg ENNReal.toReal
  apply physical_away s hh x hc ν (shiftedWindow a (s+h) i).measurable
  intro p hp
  exact Or.inr (NNReal.coe_lt_coe.mp (lt_of_le_of_lt (le_add_of_nonneg_right
    (show 0 ≤ (i.1.1.1:ℝ) by exact_mod_cast i.property.1)) hp.1.1))

theorem future_fixed (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c)
    {g : Measure Point → Data .all} {T f : Data .all → Data .all}
    (mg : Measurable g) (hg : fullArray D .all =ᵐ[P] g ∘ D.N)
    (mt : Measurable T) (ht : ∀ᵐ ν ∂P.map D.N, T (g ν) = g (physicalEdit a s hh x hc ν))
    (mf : Measurable f) (hf : futureArray D (s+h) =ᵐ[P] f ∘ fullArray D .all) :
    ∀ᵐ z ∂P.map (fullArray D .all), f (T z) = f z := by
  have mn : Measurable D.N := Measure.measurable_of_measurable_coe _ D.eval
  let U := physicalEdit a s hh x hc
  have hu := physical_law D s hh x hc
  obtain ⟨b,mb,hb⟩ := later_codes D (s+h)
  have h1 : ∀ᵐ ν ∂P.map D.N, f (g ν) = b (later a (s+h) ν) := by
    apply (ae_map_iff mn.aemeasurable (measurableSet_eq_fun (mf.comp mg)
      (mb.comp (later_meas a (s+h))))).mpr
    filter_upwards [hg,hf,hb] with ω h1 h2 h3
    exact (congrArg f h1.symm).trans (h2.symm.trans h3)
  rw [← (joint_law D mg hg).map_eq]
  have he : ∀ᵐ ν ∂P.map D.N, f (T (g ν)) = f (g ν) := by
    filter_upwards [ht,h1,hu.quasiMeasurePreserving.ae h1] with ν he h1 h2
    rw [he,h1,h2,later_preserved]
  exact (ae_map_iff mg.aemeasurable (measurableSet_eq_fun
    (mf.comp mt) mf)).mpr he

theorem same_marked_future {γ : ℝ} {b : Strong.Fixed a.val}
    (ha : RootAux.Admissible a.val γ)
    {ρ : Measure MarkedData} [IsProbabilityMeasure ρ]
    {K : Strong.Laws MarkedData} [IsMarkovKernel K] {r : Strong.Reader MarkedData}
    (hr : Strong.RepresentsFamily (MarkedLaw.{0} (α:=a) b.regular γ) ρ K r)
    (μ : Strong.State) (s : ℝ≥0) (hh : 0 < h) (x : ℝ) (hc : 1 < c) :
    ∃ (g : Measure Point → MarkedData) (T f : MarkedData → MarkedData),
      Measurable g ∧ fullArray D .all =ᵐ[P] g ∘ D.N ∧
      Function.Involutive T ∧ MeasurePreserving T ρ ρ ∧
      (∀ᵐ ν ∂P.map D.N, T (g ν) = g (physicalEdit a s hh x hc ν)) ∧
      Measurable f ∧ futureArray D (s+h) =ᵐ[P] f ∘ fullArray D .all ∧
      ∀ᵐ z ∂ρ, f (T z) = f z ∧
        Strong.tail (s+h) (r (μ,z)) = r ((r (μ,z)).val (s+h),f z) ∧
        Strong.tail (s+h) (r (μ,T z)) = r ((r (μ,T z)).val (s+h),f z) := by
  have X := Strong.realize_marked D μ (b:=b) ha hr
  have mp := (Strong.marked_original_map (b:=b) X hr).1
  obtain ⟨g,T,mg,hg,hi,mt,ht⟩ := physical_array D s hh x hc
  obtain ⟨f,mf,hf,he⟩ := Strong.marked_family_restart.{w} (b:=b) ha hr (s+h)
  have fixed := future_fixed D s hh x hc mg hg mt.measurable ht mf (hf D)
  rw [mp.map_eq] at fixed mt
  refine ⟨g,T,f,mg,hg,hi,mt,ht,mf,hf D,?_⟩
  filter_upwards [fixed,he μ,mt.quasiMeasurePreserving.ae (he μ)] with z h1 h2 h3
  exact ⟨h1,h2,by rw [h3,h1]⟩

end DotCM.Gate
#check @DotCM.Gate.later_meas
#print axioms DotCM.Gate.later_meas
#check @DotCM.Gate.later_codes
#print axioms DotCM.Gate.later_codes
#check @DotCM.Gate.later_preserved
#print axioms DotCM.Gate.later_preserved
#check @DotCM.Gate.future_fixed
#print axioms DotCM.Gate.future_fixed
#check @DotCM.Gate.same_marked_future
#print axioms DotCM.Gate.same_marked_future
