import Unified.Theory12.HeatAbsorbedProfileSource
import Unified.Theory12.HeatAbsorbedProfileLocal
noncomputable section
open MeasureTheory Set Filter Topology SheTheorem
open scoped NNReal ENNReal BoundedContinuousFunction
namespace Unified.Theory12
namespace HAP

variable {g u : ℝ → ℝ} {s t r δ M ε γ : ℝ} {I : Set ℝ}

variable {A : Set (ℝ → ℝ)} {f : ℝ → ℝ}

theorem src_cont (h : Coeff γ f) : Continuous (mapSrc h) := by
  apply continuous_iff_continuousAt.mpr
  intro a
  apply tendsto_of_subseq_tendsto
  intro b l
  obtain ⟨j,hj,hx⟩ := (tendstoInMeasure_of_tendsto_Lp l.fst_nhds).exists_seq_tendsto_ae
  exact ⟨j,src_limit h (l.comp hj.tendsto_atTop) hx⟩

def sources (γ : ℝ) (f : ℝ → ℝ) (A : Set (ℝ → ℝ)) :=
  {u | ∃ g ∈ A, ∃ r ∈ Icc (0:ℝ) 1, u = src γ f g r}

theorem source_compact (h : Coeff γ f) (hi : ∀ g ∈ A, Integrable g ∧ 0 ≤ᵐ[volume] g)
    (hc : localCompact A) : TotallyBounded (packed (sources γ f A)) := by
  obtain ⟨n,_,hn⟩ := large_box (show IsCompact (tsupport f) from h.supp)
  have a := (hc n).closure.isCompact_of_isClosed isClosed_closure
  have b := (a.prod (isCompact_univ (X:=Time))).image (src_cont h)
  apply b.totallyBounded.subset
  rintro u ⟨_,⟨g,hg,r,hr,rfl⟩,e⟩
  have m := (hi _ hg).1.indicator (show MeasurableSet (box n) from measurableSet_Icc)
  let q : One × Time := (m.toL1 _,⟨r,hr⟩)
  refine ⟨q,⟨subset_closure ⟨_,mem_image_of_mem _ hg,m.coeFn_toL1⟩,trivial⟩,?_⟩
  apply Lp.ext
  refine (val_int h q).coeFn_toL1.trans (EventuallyEq.trans ?_ e.symm)
  filter_upwards [m.coeFn_toL1,(hi _ hg).2] with x hx px
  by_cases ex : x ∈ tsupport f
  · rw [indicator_of_mem (in_box (hn x ex))] at hx
    change q.1 x = g x at hx
    simp only [valSrc,src,z,hx,abs_of_nonneg (show 0 ≤ g x from px)]
    rfl
  have zf : f x = 0 := (notMem_tsupport_iff_eventuallyEq.mp ex).self_of_nhds
  simp [valSrc,src,zf]

theorem src_uniform (hI : IsCompact I) (h : Coeff γ f)
    (hi : ∀ g ∈ A, Integrable g ∧ 0 ≤ᵐ[volume] g) (hc : localCompact A) (he : 0 < ε) :
    ∃ δ > 0, ∀ g ∈ A, ∀ v ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (0:ℝ) δ,
      (∫ x in I, |heat s (src γ f g v) x - src γ f g v x|) ≤ ε := by
  have i : ∀ u ∈ sources γ f A, Integrable u := by
    rintro _ ⟨g,hg,v,hv,rfl⟩
    exact src_int h (hi _ hg).1 (hi _ hg).2 hv.1
  obtain ⟨δ,hd,l⟩ := small_window (net hI i (source_compact h hi hc) he)
  refine ⟨δ,hd,fun g hg v hv s hs => ?_⟩
  rcases hs.1.eq_or_lt with e|e
  · simp [← e,heat,he.le]
  exact l s ⟨e,hs.2⟩ _ ⟨g,hg,v,hv,rfl⟩

end HAP
end Unified.Theory12
