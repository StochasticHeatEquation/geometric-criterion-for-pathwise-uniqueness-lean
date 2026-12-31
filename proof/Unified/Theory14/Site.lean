import Unified.Theory14.Dynamics

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace Unified.Theory14.Dual

variable {D : Finset ℤ} {L : Model D} {T : ℝ≥0} {Ω : Type}

/-- Reindex the nonnegative coordinates without adding any boundary cell. -/
def pack (D : Finset ℤ) (w : ℤ → ℝ) : Vec D := fun j => (w (coord j)).toNNReal

theorem coord_site (i : ↥D) : coord (site i) = i.val := by
  simp [site,coord]

theorem pack_site {w : ℤ → ℝ} (hw : ∀ i ∈ D, 0 ≤ w i) (i : ↥D) :
    (pack D w (site i) : ℝ) = w i := by
  rw [pack,coord_site,Real.coe_toNNReal _ (hw i i.property)]

theorem pack_ext0 {w : ℤ → ℝ} (hw : ∀ i ∈ D, 0 ≤ w i) (k : ℤ) :
    ext0 (pack D w) k = if k ∈ D then w k else 0 := by
  unfold ext0
  split
  · exact pack_site hw _
  · rfl

theorem site_drift {w : ℤ → ℝ} (hw : ∀ i ∈ D, 0 ≤ w i) (i : ↥D) :
    drift L (pack D w) (site i) =
      ((if i.val - 1 ∈ D then w (i.val - 1) else 0) +
       (if i.val + 1 ∈ D then w (i.val + 1) else 0) - 2 * w i) / (2 * L.l ^ 2) -
       (∫ z in Ici L.ε, z ∂L.κ) * L.e i * (w i) ^ L.α := by
  rw [drift,heat,coord_site,pack_ext0 hw,pack_ext0 hw,pack_site hw,first]

/-- Ordinary coordinate equations on an unstopped subinterval. The
derivative is only required on the open interval, as in Theory13.Trace. -/
theorem gap_of_coordinates {s t : ℝ} (hst : s ≤ t) (w : ℝ → ℤ → ℝ)
    (pos : ∀ r ∈ Icc s t, ∀ i ∈ D, 0 ≤ w r i)
    (cont : ∀ i ∈ D, ContinuousOn (fun r => w r i) (Icc s t))
    (eqn : ∀ r ∈ Ioo s t, ∀ i ∈ D, HasDerivAt (fun u => w u i)
      (((if i - 1 ∈ D then w r (i - 1) else 0) +
        (if i + 1 ∈ D then w r (i + 1) else 0) - 2 * w r i) / (2 * L.l ^ 2) -
       (∫ z in Ici L.ε, z ∂L.κ) * L.e i * (w r i) ^ L.α) r) :
    gap L s t (pack D (w s)) (pack D (w t)) := by
  refine ⟨fun u => pack D (w u),⟨hst,?_,?_⟩,rfl,rfl⟩
  · intro j
    obtain ⟨i,rfl⟩ := (D.orderIsoOfFin rfl).symm.surjective j
    exact (cont i i.property).congr (fun u hu => pack_site (pos u hu) i)
  · intro r hr j
    obtain ⟨i,rfl⟩ := (D.orderIsoOfFin rfl).symm.surjective j
    change HasDerivAt (fun u => (pack D (w u) (site i) : ℝ))
      (drift L (pack D (w r)) (site i)) r
    rw [site_drift (pos r (Ioo_subset_Icc_self hr))]
    apply (eqn r hr i i.property).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hr.1 hr.2] with u hu using pack_site (pos u hu) i

def laplace (L : Model D) (x w : ℤ → ℝ) :=
  Real.exp (-L.l * ∑ i ∈ D, x i * w i)

theorem test_pack (L : Model D) {x w : ℤ → ℝ} (hx : ∀ i ∈ D, 0 ≤ x i)
    (hw : ∀ i ∈ D, 0 ≤ w i) :
    test L.l (pack D x) (pack D w) = laplace L x w := by
  unfold test laplace
  rw [← (D.orderIsoOfFin rfl).symm.toEquiv.sum_comp
    (fun i => (pack D x i : ℝ) * pack D w i)]
  have h (i : ↥D) : (pack D x (site i) : ℝ) * pack D w (site i) = x i * w i := by
    rw [pack_site hx,pack_site hw]
  have he : ∑ i : ↥D, (pack D x (site i) : ℝ) * pack D w (site i) =
      ∑ i ∈ D, x i * w i := by
    simp_rw [h]
    exact Finset.sum_attach D (fun i => x i * w i)
  rw [← he]
  rfl

/-- The exact stopped-rate arrival set of Theory13.Horizon.localize. -/
def arrivals (L : Model D) (N : ℤ → Ω → Measure Raw)
    (τ : Ω → WithTop ℝ≥0) (u : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) : Set (ℤ × Raw) :=
  {a | a.1 ∈ D ∧ 1 ≤ N a.1 ω {a.2} ∧ 0 < a.2.2.2 ∧
    a.2.2.2 ≤ L.l * L.e a.1 * ((if 0 < a.2.1 ∧ (a.2.1 : WithTop ℝ≥0) ≤ τ ω
      then u (a.2.1,ω) else 0) a.1) ^ L.α}

def sample (D : Finset ℤ) (u : ℝ≥0 × Ω → ℤ → ℝ) (ω : Ω) (t : ℝ) :=
  pack D (u (t.toNNReal,ω))

theorem taken_of_localization {N : ℤ → Ω → Measure Raw}
    {τ : Ω → WithTop ℝ≥0} {u : ℝ≥0 × Ω → ℤ → ℝ} {ω : Ω}
    (safe : (T : WithTop ℝ≥0) < τ ω)
    (finite : (arrivals L N τ u ω).Finite)
    (pos : ∀ r ∈ Ioc 0 T, ∀ i ∈ D, 0 ≤ u (r,ω) i) :
    (taken L T (points D N ω) (sample D u ω)).Finite := by
  apply finite_of_arrivals (q := fun i p => L.l * L.e i *
    ((if 0 < p.1 ∧ (p.1 : WithTop ℝ≥0) ≤ τ p.2 then u p else 0) i) ^ L.α) finite
  intro p hp
  have ht : p.2.1 ∈ Ioc 0 T := ⟨NNReal.coe_pos.mp hp.2.1,NNReal.coe_le_coe.mp hp.2.2.1⟩
  have hs : (p.2.1 : WithTop ℝ≥0) ≤ τ ω := (WithTop.coe_le_coe.mpr ht.2).trans safe.le
  simp only [rate,sample,time,Real.toNNReal_coe,pack_site (pos p.2.1 ht),
    ite_eq_left (And.intro ht.1 hs),le_refl]

end Unified.Theory14.Dual
