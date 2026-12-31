import Group07.RawCount
open MeasureTheory Set Filter SheTheorem Unified ProbabilityTheory
open scoped ENNReal NNReal Topology RealInnerProductSpace BoundedContinuousFunction
noncomputable section
namespace SHEUnified.K2
open SHEClosed SHEClosed.Actual SHEClosed.Joint SHEClosed.Conditional
open SHEClosed.Actual.Tight SHEClosed.Actual.Limit
open Unified.Mild Stable Driven PathSpace
open scoped SHEClosed.Actual.Tight

variable {T k : ℕ} {a γ : ℝ} {δ : Index}
variable {Ω : Type*} [m : MeasurableSpace Ω] {P : Measure Ω}
  {F : Filtration ℝ≥0 m} {v : Paths.Field Ω}

/-- Lebesgue area on positive times, with no truncation depending on T. -/
def planeArea : Measure Plane := ((volume : Measure ℝ).restrict (Ioi 0)).prod volume

def countRate (k : ℕ) (S : Set Plane) : ℝ≥0 :=
  2 * (k:ℝ≥0)^2 * (planeArea S).toNNReal

/-- Information from the filtration at s and all disjoint finite count windows.
This allows several spatial cells in the same time interval. -/
@[instance_reducible] def countInfo (F : Filtration ℝ≥0 m) (N : Set Plane → Ω → ℕ) (s : ℝ≥0)
    (S : Set Plane) : MeasurableSpace Ω :=
  F s ⊔ ⨆ R : {R : Set Plane // MeasurableSet R ∧ planeArea R ≠ ∞ ∧ Disjoint R S},
    MeasurableSpace.comap (N R.val) inferInstance

/-- The native Poisson measure is shared by all strips and all sums at k.
The independence condition concerns only counts, regions and the filtration,
and makes no reference to any field, integral, norm or projection. -/
structure PlaneNoise (P : Measure Ω) (F : Filtration ℝ≥0 m) (k : ℕ) where
  N : Ω → Measure Plane
  eval : ∀ S, MeasurableSet S → Measurable (fun ω => N ω S)
  count : Set Plane → Ω → ℕ
  measurable : ∀ S, MeasurableSet S → planeArea S ≠ ∞ → Measurable (count S)
  version : ∀ S, MeasurableSet S → planeArea S ≠ ∞ →
    ∀ᵐ ω ∂P, N ω S = (count S ω : ℝ≥0∞)
  law : ∀ S, MeasurableSet S → planeArea S ≠ ∞ →
    P.map (count S) = poissonMeasure (countRate k S)
  past : ∀ (s : ℝ≥0) S, MeasurableSet S → planeArea S ≠ ∞ →
    (∀ p ∈ S, p.1 ≤ s) → Measurable[F s] (count S)
  fresh : ∀ (s : ℝ≥0) S, MeasurableSet S → planeArea S ≠ ∞ →
    (∀ p ∈ S, (s:ℝ) < p.1) →
    Indep (countInfo F count s S) (MeasurableSpace.comap (count S) inferInstance) P

variable {D : PlaneNoise P F k} {s : ℝ≥0} {R : Set Plane}

/-- An elementary predictable integrand and the corresponding compensated sum.
The state records the last left endpoint and the support used so far. -/
inductive OrderedCells (D : PlaneNoise P F k) (T : ℕ) :
    ℝ≥0 → Set Plane → Lp (H T) 2 (P.prod (Clock.spaceTime T)) → Lp (H T) 2 P → Prop where
  | zero : OrderedCells D T 0 ∅ 0 0
  | add {G J : Lp (H T) 2 (P.prod (Clock.spaceTime T))}
      {U Z B : Lp (H T) 2 P} {s t : ℝ≥0} {R S : Set Plane}
      (prev : OrderedCells D T s R G U) (ht : s ≤ t)
      (ms : MeasurableSet S) (fs : planeArea S ≠ ∞)
      (hs : ∀ p ∈ S, (t:ℝ) < p.1 ∧ p.1 ≤ ((T:ℝ≥0):ℝ)) (hd : Disjoint R S)
      (adapt : ∃ β : Ω → H T, Measurable[F t] β ∧ β =ᵐ[P] B)
      (input : ∀ᵐ p ∂P.prod (Clock.spaceTime T), J p =
        S.indicator (fun _ => B p.1) p.2 + G p)
      (output : ∀ᵐ ω ∂P, Z ω = (((D.count S ω:ℝ) - countRate k S) / k) • B ω) :
      OrderedCells D T t (R ∪ S) J (U+Z)

theorem area_on_strip {t : ℝ≥0} {S : Set Plane} (ms : MeasurableSet S)
    (hs : ∀ p ∈ S, (t:ℝ) < p.1 ∧ p.1 ≤ ((T:ℝ≥0):ℝ)) :
    Clock.spaceTime T S = planeArea S := by
  have sub : S ⊆ Ioc (0:ℝ) ((T:ℝ≥0):ℝ) ×ˢ univ :=
    fun p h => ⟨⟨(NNReal.coe_nonneg t).trans_lt (hs p h).1,(hs p h).2⟩,mem_univ _⟩
  have sub' : S ⊆ Ioi (0:ℝ) ×ˢ (univ : Set ℝ) :=
    fun p hp => ⟨(sub hp).1.1,mem_univ _⟩
  rw [Clock.spaceTime,planeArea,Measure.restrict_prod_eq_prod_univ,
    Measure.restrict_prod_eq_prod_univ,Measure.restrict_apply ms,Measure.restrict_apply ms,
    inter_eq_self_of_subset_left sub,inter_eq_self_of_subset_left sub']

theorem ordered_to_simple {G : Lp (H T) 2 (P.prod (Clock.spaceTime T))}
    {U : Lp (H T) 2 P} (h : OrderedCells D T s R G U) :
    SimpleCount P (Clock.spaceTime T) T k D.count G U ∧
    (∀ᵐ p ∂P.prod (Clock.spaceTime T), p.2 ∉ R → G p = 0) ∧
    ∀ r : ℝ≥0, s ≤ r → ∀ W : Set Plane, Disjoint R W →
      ∃ u : Ω → H T, Measurable[countInfo F D.count r W] u ∧ u =ᵐ[P] U := by
  induction h with
  | zero =>
    refine ⟨SimpleCount.zero,?_,?_⟩
    · filter_upwards [Lp.coeFn_zero (H T) 2 (P.prod (Clock.spaceTime T))] with p hp _
      exact hp
    · intro r _ W _
      exact ⟨fun _ => 0,measurable_const,(Lp.coeFn_zero (H T) 2 P).symm⟩
  | @add G J U Z B s t R S _ ht ms fs hs hd adapt input output ih =>
    obtain ⟨β,hβ,eβ⟩ := adapt
    have harea := area_on_strip ms hs
    have hf : Clock.spaceTime T S ≠ ∞ := ne_of_eq_of_ne harea fs
    have rate : (countRate k S : ℝ) = 2 * (k:ℝ)^2 * (Clock.spaceTime T S).toReal := by
      simp only [countRate,NNReal.coe_mul,NNReal.coe_ofNat,NNReal.coe_pow,NNReal.coe_natCast,
        harea,ENNReal.toReal]
    have hb (r : ℝ≥0) (hr : t ≤ r) (W : Set Plane) :
        Measurable[countInfo F D.count r W] β :=
      hβ.mono ((F.mono hr).trans le_sup_left) le_rfl
    refine ⟨?_,?_,?_⟩
    · obtain ⟨u,hu,eu⟩ := ih.2.2 t ht S hd
      have hi : IndepFun (fun ω => (u ω,β ω)) (D.count S) P :=
        indep_of_indep_of_le_left (D.fresh t S ms fs (fun p hp => (hs p hp).1))
          (hu.prodMk (hb t le_rfl S)).comap_le
      have hind : IndepFun (fun ω => (U ω,B ω)) (D.count S) P := by
        refine hi.congr ?_ EventuallyEq.rfl
        filter_upwards [eu,eβ] with ω hw hw'
        rw [hw,hw']
      refine SimpleCount.add ih.1 ms hf ?_ input hind (D.measurable S ms fs) rate
        (D.law S ms fs) output
      filter_upwards [ih.2.1] with p hp hx
      exact hp (fun hy => Set.disjoint_left.mp hd hy hx)
    · filter_upwards [ih.2.1,input] with p hp hj hx
      have hr : p.2 ∉ R := fun hy => hx (Or.inl hy)
      have hS : p.2 ∉ S := fun hy => hx (Or.inr hy)
      rw [hj,indicator_of_notMem hS,hp hr,zero_add]
    · intro r hr W hw
      obtain ⟨u,hu,eu⟩ := ih.2.2 r (ht.trans hr) W (hw.mono_left subset_union_left)
      have hSW : Disjoint S W := hw.mono_left subset_union_right
      have hm : Measurable[countInfo F D.count r W] (D.count S) :=
        Measurable.of_comap_le (le_sup_of_le_right (le_iSup
          (fun V : {V : Set Plane // MeasurableSet V ∧ planeArea V ≠ ∞ ∧ Disjoint V W} =>
            MeasurableSpace.comap (D.count V.val) inferInstance) ⟨S,ms,fs,hSW⟩))
      have hξ : Measurable[countInfo F D.count r W]
          (fun ω => ((D.count S ω:ℝ) - countRate k S) / k) :=
        (show Measurable (fun i : ℕ => ((i:ℝ) - countRate k S) / k) from .of_discrete).comp hm
      refine ⟨fun ω => u ω + (((D.count S ω:ℝ) - countRate k S) / k) • β ω,
        hu.add (hξ.smul (hb r hr W)),?_⟩
      filter_upwards [eu,eβ,output,Lp.coeFn_add U Z] with ω h1 h2 h3 h4
      rw [h1,h2,h4,Pi.add_apply,h3]

end SHEUnified.K2

#check SHEUnified.K2.area_on_strip
#print axioms SHEUnified.K2.area_on_strip
#check SHEUnified.K2.ordered_to_simple
#print axioms SHEUnified.K2.ordered_to_simple
