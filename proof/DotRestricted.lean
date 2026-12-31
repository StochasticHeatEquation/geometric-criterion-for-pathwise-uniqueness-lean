import DotFutureJump
import DotFutureWhite

/-! Theta is defined only on the event. Its extension agrees on the
entire event, also when the event has probability zero. The original
noise is compared only on that event. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
open Unified Unified.Stable Unified.Tail SheTheorem
open scoped NNReal ENNReal InnerProductSpace
noncomputable section
namespace DotIntegrals.Future
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
    {F : Filtration ℝ≥0 m} {r T : ℝ≥0} {C : Set Ω} {p : Ω → Ω}

variable {θ : C → Ω}

def total (θ : C → Ω) := Function.extend (Subtype.val : C → Ω) θ id

theorem total_on (θ : C → Ω) (x : C) : total θ x.val = θ x :=
  Subtype.val_injective.extend_apply θ id x

structure RestrictedMap (P : Measure Ω) (F : Filtration ℝ≥0 m)
    (r T : ℝ≥0) (C : Set Ω) (θ : C → Ω) : Prop where
  event : MeasurableSet[F r] C
  meas : Measurable θ
  dom : ∃ K : ℝ≥0∞, K ≠ ∞ ∧ (P.comap (Subtype.val : C → Ω)).map θ ≤ K • P
  past : ∀ s : ℝ≥0, r ≤ s → s ≤ T → ∀ A : Set Ω,
    MeasurableSet[F s] A → MeasurableSet[F s] (Subtype.val '' (θ ⁻¹' A))

theorem RestrictedMap.extend (R : RestrictedMap P F r T C θ) :
    Restriction P F r T C (total θ) := by
  have hc : MeasurableSet C := F.le r _ R.event
  have hm : Measurable (total θ) :=
    (MeasurableEmbedding.subtypeVal hc).measurable_extend R.meas measurable_id
  refine ⟨R.event,hm,?_,?_⟩
  · obtain ⟨K,hK,hd⟩ := R.dom
    refine ⟨K,hK,?_⟩
    have he : total θ ∘ (Subtype.val : C → Ω) = θ := funext (total_on θ)
    rw [← map_comap_subtypeVal hc P,Measure.map_map hm measurable_subtypeVal,he]
    exact hd
  · intro s hrs hst A ha
    have he : C ∩ (total θ) ⁻¹' A = Subtype.val '' (θ ⁻¹' A) := by
      ext x
      constructor
      · intro h
        refine ⟨⟨x,h.1⟩,?_,rfl⟩
        rw [mem_preimage,← total_on θ ⟨x,h.1⟩]
        exact h.2
      · rintro ⟨y,hy,rfl⟩
        exact ⟨y.property,by rwa [mem_preimage,total_on]⟩
    rw [he]
    exact R.past s hrs hst A ha

theorem RestrictedMap.transfer (R : RestrictedMap P F r T C θ) {G : Ω → Ω → Prop}
    (h : ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω), G x.val (θ x)) :
    ∀ᵐ ω ∂P, ω ∈ C → G ω (total θ ω) := by
  have hc : MeasurableSet C := F.le r _ R.event
  apply (ae_restrict_iff' hc).mp
  apply (ae_restrict_iff_subtype hc).mpr
  filter_upwards [h] with x hx
  rw [total_on]
  exact hx

variable [IsProbabilityMeasure P] [F.IsComplete P] [F.IsRightContinuous]
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {H : ℝ≥0 → Ω → ℝ → E}

def star (r T : ℝ≥0) (θ : C → Ω) (H : ℝ≥0 → Ω → ℝ → E) :=
  pulled r T C (total θ) H

theorem star_on (θ : C → Ω) (H : ℝ≥0 → Ω → ℝ → E) (x : C)
    {s : ℝ≥0} (hs : s ∈ Ioc r T) (y : ℝ) :
    star r T θ H s x.val y = H s (θ x) y := by
  rw [star,pulled_in H x.property hs,total_on]

theorem star_off (θ : C → Ω) (H : ℝ≥0 → Ω → ℝ → E) {ω : Ω} (h : ω ∉ C)
    (s : ℝ≥0) (y : ℝ) : star r T θ H s ω y = 0 :=
  pulled_out H h s y

theorem restricted_white (R : RestrictedMap P F r T C θ) (W : WhiteNoise P F)
    (noise : ∀ (s u : ℝ≥0), r ≤ s → s ≤ u → u ≤ T → ∀ A : SpatialCell,
      ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω),
        W.value (A.rectangle s u) x.val = W.value (A.rectangle s u) (θ x))
    (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock 2 r T H ω ≠ ∞) :
    ∃ (hp : Pred F (star r T θ H)) (hu : ∀ᵐ ω ∂P, clock 2 r T (star r T θ H) ω ≠ ∞)
      (s : Set E), s.Countable ∧ ∃ (b : HilbertBasis s ℝ E) (M L : ℝ≥0 → Ω → E),
        Walsh W b h hf M ∧ Walsh W b hp hu L ∧
          ∀ᵐ ω ∂P, L T ω = C.indicator (M T ∘ total θ) ω := by
  have hw : SameWhite W r T C (total θ) := fun s u hs hsu hu A =>
    R.transfer (G:=fun x y => W.value (A.rectangle s u) x = W.value (A.rectangle s u) y)
      (noise s u hs hsu hu A)
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  obtain ⟨hp,hu,M,L,hm,hl,he⟩ := restricted_future_white R.extend hw b h hf
  exact ⟨hp,hu,s,hs,b,M,L,hm,hl,he⟩

theorem restricted_jump {a : Index} (R : RestrictedMap P F r T C θ) (D : MarkedPRM a P F)
    (noise : ∀ᵐ x : C ∂P.comap (Subtype.val : C → Ω),
      (D.N x.val).restrict (region r T) = (D.N (θ x)).restrict (region r T))
    (h : Pred F H) (hf : ∀ᵐ ω ∂P, clock a.val r T H ω ≠ ∞) :
    Pred F (star r T θ H) ∧ (∀ᵐ ω ∂P, clock a.val r T (star r T θ H) ω ≠ ∞) ∧
    ∃ s : Set E, s.Countable ∧ ∃ (b : HilbertBasis s ℝ E) (M L : ℝ≥0 → Ω → E),
      Jump b D H r T univ M ∧ Jump b D (star r T θ H) r T univ L ∧
        ∀ᵐ ω ∂P, L T ω = C.indicator (M T ∘ total θ) ω := by
  have hw : SameMarks D r T C (total θ) :=
    R.transfer (G:=fun x y => (D.N x).restrict (region r T) = (D.N y).restrict (region r T)) noise
  obtain ⟨s,hs,⟨b⟩⟩ := basis_exists E
  letI : Countable s := hs.to_subtype
  obtain ⟨hp,hu,M,L,hm,hl,he⟩ := restricted_future_jump R.extend hw b h hf
  exact ⟨hp,hu,s,hs,b,M,L,hm,hl,he⟩

end DotIntegrals.Future
end
