import Group12Main.SumSpectral
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
/- Terminal distributions suffice. The same joint limit is used for both
   marginals, order and every positive disagreement threshold. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology SheTheorem Unified
open Unified.Local17 Unified.Local17.Physical
open scoped NNReal ENNReal BoundedContinuousFunction
namespace SHEUnified.Group12.Terminal
local instance : BorelSpace FM := Theory15.stateBorel
local instance : SecondCountableTopology FM := Theory15.stateSecondCountable


theorem fm_regular : RegularSpace FM := by
  let e := fun μ : FM => fun f : ℝ →ᵇ ℝ => ∫ x, f x ∂μ.toMeasure
  have he : IsInducing e := by
    apply isInducing_iff_nhds.mpr
    intro μ
    apply le_antisymm
    · apply map_le_iff_le_comap.mp
      exact tendsto_pi_nhds.mpr
        (FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp (show Tendsto (id : FM → FM) (𝓝 μ) (𝓝 μ) from tendsto_id))
    · have ht : Tendsto e (comap e (𝓝 (e μ))) (𝓝 (e μ)) := map_comap_le
      have hi : Tendsto (id : FM → FM) (comap e (𝓝 (e μ))) (𝓝 μ) :=
        FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr (tendsto_pi_nhds.mp ht)
      simpa only [Tendsto,Filter.map_id] using hi
  exact he.regularSpace

attribute [local instance] fm_regular
theorem fm_metrizable : TopologicalSpace.MetrizableSpace FM :=
  TopologicalSpace.metrizableSpace_of_t3_secondCountable FM
attribute [local instance] fm_metrizable

def ordered : Set (FM × FM) := {z | z.2.toMeasure ≤ z.1.toMeasure}

theorem ordered_closed : IsClosed ordered := by
  classical
  apply isClosed_iff_forall_filter.mpr
  intro z l ne sub lim
  let h : ordered ∈ l := le_principal_iff.mp sub
  have e : ∀ᶠ x in l, x ∈ ordered := h
  let W := fun x : FM × FM => if x ∈ ordered then x.2 else x.1
  have eq : W =ᶠ[l] Prod.snd := e.mono fun x hx => ite_eq_left hx
  have hu : Tendsto Prod.snd l (𝓝 z.2) := (continuous_snd.tendsto z).mono_left lim
  have hx : Tendsto Prod.fst l (𝓝 z.1) := (continuous_fst.tendsto z).mono_left lim
  refine Increment.ordered_limit hx (hu.congr' eq.symm) ?_
  intro x
  unfold W
  split
  · assumption
  · exact le_rfl

abbrev Coupling := ProbabilityMeasure (FM × FM)

theorem limit_exists (q : ℕ → Coupling)
    (hi : IsTightMeasureSet (Set.range fun n => (q n).toMeasure.fst))
    (lo : IsTightMeasureSet (Set.range fun n => (q n).toMeasure.snd)) :
    ∃ p : Coupling, Tendsto q (↑(Ultrafilter.of (atTop : Filter ℕ)) : Filter ℕ) (𝓝 p) := by
  let s := {p : Measure (FM × FM) | ∃ r ∈ Set.range q, r.toMeasure = p}
  have eq (f : Measure (FM × FM) → Measure FM) : f '' s = Set.range fun n => f (q n).toMeasure := by
    ext r
    constructor
    · rintro ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
      exact ⟨n,rfl⟩
    · rintro ⟨n,rfl⟩
      exact ⟨_,⟨_,⟨n,rfl⟩,rfl⟩,rfl⟩
  have tight : IsTightMeasureSet s := IsTightMeasureSet.prodMk
    (by rw [eq]; exact hi) (by rw [eq]; exact lo)
  have hc := isCompact_closure_of_isTightMeasureSet (S := Set.range q) tight
  let u := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨p,_,hp⟩ := hc.ultrafilter_le_nhds (u.map q) (by
    apply le_principal_iff.mpr
    exact show ∀ᶠ n in (u : Filter ℕ), q n ∈ closure (Set.range q) from
      .of_forall fun n => subset_closure ⟨n,rfl⟩)
  exact ⟨p,hp⟩

theorem limit_open {ι : Type*} {l : Filter ι} [l.NeBot] {q : ι → Coupling} {p : Coupling}
    (hp : Tendsto q l (𝓝 p)) {A : Set (FM × FM)} (op : IsOpen A) {c : ℝ≥0∞}
    (h : ∀ᶠ n in l, (q n).toMeasure A ≤ c) : p.toMeasure A ≤ c :=
  (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hp op).trans
    (liminf_le_of_frequently_le' h.frequently)

end SHEUnified.Group12.Terminal
end

#print axioms SHEUnified.Group12.Terminal.ordered_closed
#print axioms SHEUnified.Group12.Terminal.limit_exists
#print axioms SHEUnified.Group12.Terminal.limit_open
