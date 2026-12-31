import Unified.Theory14.Dual
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {s t : ℝ} {D : Finset ℤ}

/-- Left-hand maximum argument of Theory11.Flow, localized to an interior time. -/
theorem left_derivative {u d : ℝ} {f : ℝ → ℝ} (hs : s < u) (ht : u ≤ t)
    (hd : HasDerivAt f d u) (hm : ∀ r ∈ Icc s t, f r ≤ f u) : 0 ≤ d := by
  have h : HasDerivWithinAt f d (Iio u) u := hd.hasDerivWithinAt
  apply ge_of_tendsto ((hasDerivWithinAt_iff_tendsto_slope' self_notMem_Iio).mp h)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hs)]
    with r hr hsr
  have hru : r < u := hr
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr (hm r ⟨le_of_lt hsr, hru.le.trans ht⟩))
    (sub_nonpos.mpr hru.le)

/-- No differentiability at jump times is used. First work up to an interior
time and then pass to the closed interval by continuity. -/
theorem maximum_principle {n : ℕ} (f : Fin n → ℝ → ℝ)
    (cont : ∀ i, ContinuousOn (f i) (Icc s t)) (init : ∀ i, f i s ≤ 0)
    (diff : ∀ u ∈ Ioo s t, ∀ i, 0 < f i u → (∀ j, f j u ≤ f i u) →
      ∃ d, HasDerivAt (f i) d u ∧ d ≤ 0)
    (r : ℝ) (hr : r ∈ Icc s t) (j : Fin n) : f j r ≤ 0 := by
  rcases (hr.1.trans hr.2).eq_or_lt with he | hst
  · rw [le_antisymm (hr.2.trans he.ge) hr.1]
    exact init j
  refine le_on_closure (s := Ioo s t) (f := f j) (g := fun _ => 0) ?_
    (by rw [closure_Ioo hst.ne]; exact cont j) continuousOn_const
    (show r ∈ closure (Ioo s t) by rwa [closure_Ioo hst.ne])
  intro v hv
  by_contra! hj
  obtain ⟨δ,hδ,hd⟩ := exists_pos_mul_lt hj (v - s)
  let H (i : Fin n) (u : ℝ) := f i u - (u-s)*δ
  have hmax (i : Fin n) : ∃ u ∈ Icc s v, IsMaxOn (H i) (Icc s v) u :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hv.1.le)
      (((cont i).mono (Icc_subset_Icc_right hv.2.le)).sub
        ((continuousOn_id.sub continuousOn_const).mul continuousOn_const))
  choose τ hτ hbest using hmax
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => H k (τ k)) ⟨j,Finset.mem_univ _⟩
  have best (k : Fin n) (u : ℝ) (hu : u ∈ Icc s v) : H k u ≤ H i (τ i) :=
    (show H k u ≤ H k (τ k) from hbest k hu).trans (hi k (Finset.mem_univ _))
  have pos : 0 < H i (τ i) := (sub_pos.mpr hd).trans_le (best j v ⟨hv.1.le,le_rfl⟩)
  have hs : s < τ i := by
    apply lt_of_le_of_ne (hτ i).1
    intro he
    have h0 : H i s ≤ 0 := by simpa [H] using init i
    exact pos.not_ge (he ▸ h0 : H i (τ i) ≤ 0)
  have hp : 0 < f i (τ i) :=
    (mul_nonneg (sub_nonneg.mpr hs.le) hδ.le).trans_lt (sub_pos.mp pos)
  obtain ⟨d,hf,hn⟩ := diff (τ i) ⟨hs,(hτ i).2.trans_lt hv.2⟩ i hp
    (fun k => (sub_le_sub_iff_right _).mp (best k (τ i) (hτ i)))
  have he : HasDerivAt (H i) (d - 1 * δ) (τ i) :=
    hf.sub (((hasDerivAt_id' (τ i)).sub_const s).mul_const δ)
  have := left_derivative hs (hτ i).2 he (best i)
  linarith

variable (L : Model D)

def first := ∫ z, z ∂L.κ.restrict (Ici L.ε)

theorem first_nonneg : 0 ≤ first L := by
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_mem (μ := L.κ) measurableSet_Ici] with z hz using L.hε.le.trans hz

def ext0 (x : Vec D) (k : ℤ) : ℝ :=
  if h : k ∈ D then x (site ⟨k,h⟩) else 0

def coord (j : Fin D.card) : ℤ := (D.orderIsoOfFin rfl j).val

def heat (x : Vec D) (j : Fin D.card) : ℝ :=
  (ext0 x (coord j - 1) + ext0 x (coord j + 1) - 2 * x j) / (2 * L.l ^ 2)

def drift (x : Vec D) (j : Fin D.card) : ℝ :=
  heat L x j - first L * L.e (coord j) * (x j : ℝ) ^ L.α

theorem max_drift {x y : Vec D} (i : Fin D.card) (hi : (y i : ℝ) ≤ x i)
    (hm : ∀ j, (x j : ℝ) - y j ≤ (x i : ℝ) - y i) :
    drift L x i ≤ drift L y i := by
  have hn (k : ℤ) : ext0 x k - ext0 y k ≤ (x i : ℝ) - y i := by
    unfold ext0
    split
    · exact hm _
    · simpa using sub_nonneg.mpr hi
  unfold drift heat
  apply sub_le_sub
  · apply div_le_div_of_nonneg_right _ (by positivity)
    linarith [hn (coord i - 1),hn (coord i + 1)]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (y i).coe_nonneg hi (zero_le_one.trans L.hα.le))
    (mul_nonneg (first_nonneg L) (indicator_nonneg L (D.orderIsoOfFin rfl i)))

structure Arc (s t : ℝ) (x : ℝ → Vec D) : Prop where
  ordered : s ≤ t
  cont : ∀ i, ContinuousOn (fun r => (x r i : ℝ)) (Icc s t)
  eqn : ∀ r ∈ Ioo s t, ∀ i,
    HasDerivAt (fun u => (x u i : ℝ)) (drift L (x r) i) r

variable {L} {x y : ℝ → Vec D}

theorem arc_order (hx : Arc L s t x) (hy : Arc L s t y) (h : x s ≤ y s) :
    x t ≤ y t := by
  intro j
  apply NNReal.coe_le_coe.mp
  apply sub_nonpos.mp
  refine maximum_principle (fun i r => (x r i : ℝ) - y r i)
    (fun i => (hx.cont i).sub (hy.cont i)) (fun i => sub_nonpos.mpr (h i))
    ?_ t ⟨hx.ordered,le_rfl⟩ j
  intro u hu i hi hm
  exact ⟨_,(hx.eqn u hu i).sub (hy.eqn u hu i),
    sub_nonpos.mpr (max_drift L i (sub_pos.mp hi).le hm)⟩

theorem arc_bound (hx : Arc L s t x) {b : Vec D} (h : x s ≤ b) (j : Fin D.card) :
    x t j ≤ ∑ i, b i := by
  let C : ℝ := ((∑ i, b i : ℝ≥0) : ℝ)
  apply NNReal.coe_le_coe.mp
  apply sub_nonpos.mp
  refine maximum_principle (fun i r => (x r i : ℝ) - C)
    (fun i => (hx.cont i).sub continuousOn_const)
    (fun i => sub_nonpos.mpr (NNReal.coe_le_coe.mpr ((h i).trans
      (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ i))))) ?_
    t ⟨hx.ordered,le_rfl⟩ j
  intro u hu i _ hm
  refine ⟨_,(hx.eqn u hu i).sub_const C,?_⟩
  have hz : drift L 0 i = 0 := by
    simp [drift,heat,ext0,Real.zero_rpow (zero_lt_one.trans L.hα).ne']
  exact (max_drift L (x := x u) (y := 0) i (x u i).coe_nonneg (fun k => by
    simpa using (sub_le_sub_iff_right C).mp (hm k))).trans hz.le

/-- Extend the endpoint map on existing arcs by the supremum of endpoints
started below x. No extension is ever evaluated on a gap without a witness. -/
def endpoints (L : Model D) (s t : ℝ) (b : Vec D) (j : Fin D.card) : Set ℝ≥0 :=
  insert 0 {z | ∃ x, Arc L s t x ∧ x s ≤ b ∧ z = x t j}

theorem endpoints_bdd (L : Model D) (s t : ℝ) (b : Vec D) (j : Fin D.card) :
    BddAbove (endpoints L s t b j) := by
  refine ⟨∑ i, b i,?_⟩
  rintro _ (rfl | ⟨x,hx,h,rfl⟩)
  · exact zero_le
  exact arc_bound hx h j

def flow (L : Model D) (s t : ℝ) : Vec D →o Vec D where
  toFun b j := sSup (endpoints L s t b j)
  monotone' := by
    intro b c h j
    apply csSup_le_csSup (endpoints_bdd L s t c j) ⟨0,Or.inl rfl⟩
    rintro _ (rfl | ⟨x,hx,hs,rfl⟩)
    · exact Or.inl rfl
    exact Or.inr ⟨x,hx,hs.trans h,rfl⟩

theorem arc_flow (hx : Arc L s t x) : x t = flow L s t (x s) := by
  funext j
  change x t j = sSup (endpoints L s t (x s) j)
  apply le_antisymm
  · exact le_csSup (endpoints_bdd _ _ _ _ _) (Or.inr ⟨x,hx,le_rfl,rfl⟩)
  · apply csSup_le ⟨0,Or.inl rfl⟩
    rintro _ (rfl | ⟨y,hy,h,rfl⟩)
    · exact zero_le
    exact arc_order hy hx h j

end Unified.Theory14.Dual
