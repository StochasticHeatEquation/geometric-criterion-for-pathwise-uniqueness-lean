import Unified.CoupleTrajectory
import Unified.CoupleSupport
import Unified.CoupleFiberPair

/-! Fixed-start path maps and the conditional law of the whole path.
The Borel track uses dense-time observations. All-time equality follows
from right continuity, including at random jump times. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Couple
universe u v w
variable {Ω : Type u} {Δ : Type v} {Γ : Type w} {E : Type*}
    {H U : MeasurableSpace Ω} {A B N : MeasurableSpace Δ}
    [m : MeasurableSpace Ω] [d : MeasurableSpace Δ] [c : MeasurableSpace Γ]
    [n : MeasurableSpace E] {P : Measure Ω} {Q : Measure Δ} {R : Measure Γ}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]
    {X : Γ → Ω} {Y : Γ → Δ} {L : Ω → E} {K : Δ → E}


abbrev Trajectory := ℝ≥0 → FiniteMeasure ℝ

def trajectory (Z : Paths.Process Ω) (ω : Ω) : Trajectory := fun t => Z t ω

structure Realizes (P : Measure Ω) (Z : Paths.Process Ω) (L : Ω → E)
    (k : E → Trajectory) : Prop where
  measurable : Measurable k
  cadlag : ∀ e, IsCadlag (k e)
  agrees : ∀ᵐ ω ∂P, trajectory Z ω = k (L ω)

variable {Z : Paths.Process Ω} {T : Paths.Process Δ}
    {F : Filtration ℝ≥0 m} {G : Filtration ℝ≥0 d} {k : E → Trajectory}

theorem Joining.realizes [MeasurableEq E]
    {X Y : Δ → Ω} (j : Joining P U Q X Y)
    (hc : Core P) (hl : Measurable L) (hu : n.comap L ≤ U)
    (hs : U ≤ augment P (n.comap L)) (hz : Adapted F Z)
    (hcad : ∀ᵐ ω ∂P, IsCadlag (trajectory Z ω))
    (he : ∀ᵐ z ∂Q, ∀ t, Z t (X z) = Z t (Y z)) :
    ∃ b : E → Trajectory, Realizes P Z L b := by
  let f := encodePath ∘ trajectory Z
  have hm : Measurable f := measurable_track (fun t => (hz t).mono (F.le t) le_rfl)
  have hag : f ∘ X =ᵐ[Q] f ∘ Y := he.mono fun _ h => congrArg encodePath (funext h)
  obtain ⟨g,hg,hge⟩ := j.factor hu hs hm hag
  have hfull : ∀ᵐ e ∂P.map L, ∃ p : Trajectory, IsCadlag p ∧ encodePath p = g e := by
    apply hc.support hl
    filter_upwards [hcad,hge] with ω hω heq
    exact ⟨_,hω,heq⟩
  obtain ⟨b,hb,hbc,hbg⟩ := reconstruct_path hg hfull
  refine ⟨b,hb,hbc,?_⟩
  filter_upwards [hcad,hge,ae_of_ae_map hl.aemeasurable hbg] with ω hω heq heq'
  exact encodePath_inj hω (hbc _) (heq.trans heq'.symm)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R] in
theorem Fiber.realizes (j : Fiber P Q R L K X Y) (hl : Measurable L)
    (hz : Adapted F Z) (hcad : ∀ᵐ ω ∂P, IsCadlag (trajectory Z ω))
    (ht : Realizes Q T K k) (he : ∀ᵐ z ∂R, ∀ t, Z t (X z) = T t (Y z)) :
    Realizes P Z L k := by
  let f := encodePath ∘ trajectory Z
  have hm : Measurable f := measurable_track (fun t => (hz t).mono (F.le t) le_rfl)
  have ha : f =ᵐ[P] encodePath ∘ k ∘ L := by
    rw [← j.left.map_eq]
    refine (ae_map_iff j.left.measurable.aemeasurable
      (measurableSet_eq_fun hm (measurable_encodePath.comp (ht.measurable.comp hl)))).mpr ?_
    filter_upwards [j.agree,j.right.quasiMeasurePreserving.ae ht.agrees,he] with z heq hty hx
    exact congrArg encodePath ((funext hx).trans (hty.trans (congrArg k heq.symm)))
  refine ⟨ht.measurable,ht.cadlag,?_⟩
  filter_upwards [hcad,ha] with ω hω heq
  exact encodePath_inj hω (ht.cadlag _) heq

theorem Realizes.dirac (h : Realizes P Z L k) (hl : Measurable L) :
    ∀ᵐ ω ∂P, condDistrib (encodePath ∘ trajectory Z) L P (L ω) =
      Measure.dirac (encodePath (trajectory Z ω)) := by
  have he : encodePath ∘ trajectory Z =ᵐ[P] (encodePath ∘ k) ∘ L :=
    h.agrees.mono fun _ hx => congrArg encodePath hx
  rw [condDistrib_congr_left he]
  filter_upwards [h.agrees,ae_of_ae_map hl.aemeasurable
    (condDistrib_comp_self hl.aemeasurable (measurable_encodePath.comp h.measurable))] with ω hw hy
  rw [hy,Kernel.deterministic_apply,hw]
  rfl

end Unified.Couple
