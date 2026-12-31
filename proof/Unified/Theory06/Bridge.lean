import Unified.Theory06.Legacy
import Unified.Theory06.Link
import Unified.Theory06.Conclusion
import Unified.Theory06.Tiers

noncomputable section
namespace Unified.Theory06.Packed

theorem weighted_eq (xs : List Legacy.Row) (data i : ℕ) :
    Legacy.weighted i xs data = total i (xs.map Legacy.Row.coefficients) data := by
  induction xs generalizing data with
  | nil => rfl
  | cons x xs ih =>
    simp only [Legacy.weighted, List.map_cons, total, ih, Legacy.readSigned, signed]

def bandOf (ray : Legacy.Ray) : Band :=
  match ray.duals with
  | [d] => ⟨d.band.b,d.band.c,d.data⟩
  | _ => ⟨0,0,0⟩

theorem project {xs : List Legacy.Row} {d : Bool} {v : ℕ} {ray : Legacy.Ray}
    (h : Legacy.WholeRay xs d v ray) (hRay : Legacy.rayTest ray = true) :
    0 < (bandOf ray).b ∧ Affine 0 (bandOf ray).b (bandOf ray).c 0
      (diff d v (xs.map Legacy.Row.coefficients) (bandOf ray).data) := by
  have cov := Legacy.raySound ray hRay
  unfold Legacy.ValidRay at cov
  unfold Legacy.WholeRay at h
  unfold bandOf
  cases he : ray.duals with
  | nil => simp [he] at h
  | cons z zs =>
    cases zs with
    | cons w ws => simp [he] at h
    | nil =>
      rw [he] at cov h
      obtain ⟨ha,hd,_,_,_,ht⟩ := h
      cases cov with
      | step ok _ _ =>
        refine ⟨ok.2.2.1, ?_⟩
        unfold Legacy.Affine at ht
        simp only [weighted_eq, ha, hd] at ht
        exact ht

/-- No table replay here. The two verified Boolean predicates supply the
row signs, common drop bit, weight data and the strictly positive denominator. -/
theorem from_groupSound {xs : List Legacy.Row} {r : Corners} {rays : List Legacy.Ray}
    {y : Row} (valid : ∀ x ∈ xs, dot (support x.coefficients) y ≤ 0)
    (test : Legacy.groupTest xs (rows r) rays = true)
    (ray : ∀ z ∈ rays, Legacy.rayTest z = true) : Group y 1 (unpack r) := by
  obtain ⟨_,cnt,sg,ok⟩ := Legacy.groupSound test
  apply eight (xs := xs.map Legacy.Row.coefficients) (rays := rays.map bandOf)
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hw
    exact valid x hx
  · simpa using cnt
  · exact sg
  · intro z hz
    rw [List.zip_map_right] at hz
    obtain ⟨⟨v,q⟩,hq,rfl⟩ := List.mem_map.mp hz
    exact project (ok (v,q) hq) (ray q (List.of_mem_zip hq).2)

/-- Actual ceiling lift of a degree-21 control line, even for signed inputs. -/
theorem lifted (a : ℕ → ℤ) {t : ℝ} (ht : UnitPt t) :
    evalI 21 t a ≤ mix t (Legacy.chord 21 a 0) (Legacy.chord 21 a 21) := by
  apply chord21 a (Legacy.chord 21 a 0) (Legacy.chord 21 a 21) ht
  intro i hi
  exact Legacy.chord_bound a (by decide : 0 < 21) hi

/-- The eight endpoint rows are linked to the original 22 controls, with no
extra assumption of continuous domination. -/
def ChordRows (A : Tensor) (r : Corners) : Prop :=
  ∀ i ≤ 1, ∀ j ≤ 1, ∀ c < 15, ∀ k ≤ 1,
    unpack r k i j c = Legacy.chord 21 (fun l => A l i j c) (21*k)

theorem terminal {xs : List Legacy.Row} {r : Corners} {rays : List Legacy.Ray}
    {y : Row} {A : Tensor} (valid : ∀ x ∈ xs, dot (support x.coefficients) y ≤ 0)
    (test : Legacy.groupTest xs (rows r) rays = true)
    (ray : ∀ z ∈ rays, Legacy.rayTest z = true) (link : ChordRows A r) : Amplitude y A := by
  refine Amplitude.chord (B := unpack r) ?_ (from_groupSound valid test ray)
  intro i hi j hj c hc k hk
  rw [link i hi j hj c hc 0 (by decide), link i hi j hj c hc 1 le_rfl]
  exact Legacy.chord_bound (fun l => A l i j c) (by decide : 0 < 21) hk

theorem checked_leaf {xs : List Legacy.Row} {r : Corners} {rays : List Legacy.Ray}
    {y P : Row} {A : Tensor} {v u w x β J : ℝ}
    (valid : ∀ z ∈ xs, dot (support z.coefficients) y ≤ 0)
    (test : Legacy.groupTest xs (rows r) rays = true)
    (ray : ∀ z ∈ rays, Legacy.rayTest z = true) (link : ChordRows A r)
    (hy : Bounds y) (hv : UnitPt v) (hu : UnitPt u) (hw : UnitPt w)
    (hx : 1/3 ≤ x) (hb : β ≤ 1/2) (hp : (2-β)*x + β ≤ 1)
    (sign : (2-β)*x + β ≤ 1 → 0 ≤ J)
    (h5 : P 5 = -2*((2-β)*x)*(119/100)*J)
    (omitted : ∀ i ∈ [2,13,15,16,17,18], P i = 0)
    (controls : ∀ j < 15, P (label j) + (if j = 0 then 1/2^28 else 0) ≤
      poly A v u w j / 2^38) :
    P 19 < 0 ∧ P 20 < 0 ∧ (∑ i ∈ Finset.range 19, P i * y i) ≤ -(1 / 2^28) :=
  certificate_leaf (terminal valid test ray link) hy hv hu hw hx hb hp sign h5 omitted controls

#print axioms lifted
#print axioms checked_leaf
end Unified.Theory06.Packed
