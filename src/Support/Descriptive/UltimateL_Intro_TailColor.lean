import UltimateL_Intro_CantorFusion

/-!
# A concrete obstruction to universal Baireness

A colour class of reals which switches under eventual complementation
of a fixed digit has no Baire property on the embedded Cantor space.
The digit and the complementary label may be any distinct naturals.
-/

namespace UltimateL.Intro.Category
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Descriptive
universe u
variable {M : Structure.{u}} {w X T n A R d e x r f : M.Domain}

/-- On the tail, the set of coordinates labelled d is complemented.
There is deliberately no requirement on the initial coordinates. -/
set_predicate TailColor / tailColor_m (w R d A) in M :=
  ⟪∀ r ∈ R, ∀ s ∈ R, ∀ n ∈ w,
    (∀ i ∈ w, i ∉ n → (rd_entry0_sat_l(i,d,s) ↔ ¬rd_entry0_sat_l(i,d,r))) →
    (r ∈ A ↔ s ∉ A)⟫

theorem tailColor_delta {k} (w R d A : Term k) : (tailColor_m w R d A).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .forallMem _ <| .imp
    (.forallMem _ (.imp (.neg (.mem ..)) (.iff (rd_entry0_delta_l ..)
      (.neg (rd_entry0_delta_l ..))))) (.iff (.mem ..) (.neg (.mem ..)))

set_predicate Char / char_m (w d e x r) in M :=
  ⟪fn0_sat_l(w,w,r) ∧ ∀ i j, rd_entry0_sat_l(i,j,r) ↔ i ∈ w ∧
    ((i ∈ x ∧ Formula.satisfies_extensionalEq_iff_eq(j,d)) ∨
      (i ∉ x ∧ Formula.satisfies_extensionalEq_iff_eq(j,e)))⟫

theorem Char.digit (h : Char (M := M) w d e x r) (ne : d ≠ e)
    {i} (hi : M.mem i w) : Rd_entry_d i d r ↔ M.mem i x := by
  rw [h.2 i d]
  simp [hi, ne]

theorem char_exists (Z : M.Models ZF) (hd : M.mem d w) (he : M.mem e w) (x : M.Domain) :
    ∃ r, Char (M := M) w d e x r := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ (point) r, fn, gr := ⟪i ∈ w ↦ j ∈ w | (i ∈ x ∧ j = d) ∨ (i ∉ x ∧ j = e)⟫ using I
  case value =>
    intro i _
    by_cases h : M.mem i x
    · exact ⟨d, hd, Or.inl ⟨h, rfl⟩, fun _ v => v.elim (fun ok => ok.2.symm) (fun bad => (bad.1 h).elim)⟩
    · exact ⟨e, he, Or.inr ⟨h, rfl⟩, fun _ v => v.elim (fun bad => (h bad.1).elim) (fun ok => ok.2.symm)⟩
  exact ⟨r, fn0_of_function_l (ZF.modelsKP Z) fn, gr⟩

theorem Char.unique (Z : M.Models ZF) {s}
    (h : Char (M := M) w d e x r) (k : Char (M := M) w d e x s) : r = s :=
  Structure.IsSetRelation.eq_of_pairMember_iff Z.1
    (fn0_function_l (ZF.modelsKP Z) h.1).1.1 (fn0_function_l (ZF.modelsKP Z) k.1).1.1
    (fun i j => (h.2 i j).trans (k.2 i j).symm)

/-- Continuous characteristic-function map from 𝒫(ω) to ω^ω. -/
theorem char_map (Z : M.Models ZF) (space : CantorSpace M w X T)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP Z)) w R) (hd : M.mem d w) (he : M.mem e w) :
    ∃ f, Continuous (M := M) w R X T f ∧
      ∀ x r, Rd_entry_d x r f → Char (M := M) w d e x r := by
  let I := kp_pair_l (ZF.modelsKP Z)
  obtainₛ (point) f, hf, gr := ⟪x ∈ X ↦ r ∈ R | Char(w,d,e,x,r)⟫ using I
  case value =>
    intro x _
    obtain ⟨r, h⟩ := char_exists Z hd he x
    exact ⟨r, (reals.2 r).mpr (fn0_function_l (ZF.modelsKP Z) h.1), h,
      fun _ k => Char.unique Z h k⟩
  refine ⟨f, ⟨fn0_of_function_l (ZF.modelsKP Z) hf, ?_⟩, fun x r v => ((gr x r).mp v).2⟩
  intro i hi j hj
  obtainₛ U, hu := ⟪x ∈ X | (i ∈ x ∧ j = d) ∨ (i ∉ x ∧ j = e)⟫
  refine ⟨U, (space.2.2 _).mpr ⟨fun x hx => ((hu x).mp hx).1, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨m, next, hm⟩ := space.1.1.2 i hi
    refine ⟨m, hm, fun y hy eq => (hu y).mpr ⟨hy, ?_⟩⟩
    rw [← eq i next.predecessor_mem]
    exact ((hu x).mp hx).2
  · intro x hx
    constructor
    · intro xu
      obtain ⟨r, hr, xr⟩ := hf.2.2 x hx
      exact ⟨r, hr, xr, (((gr x r).mp xr).2.2 i j).mpr ⟨hi, ((hu x).mp xu).2⟩⟩
    · rintro ⟨r, _, xr, ij⟩
      exact (hu x).mpr ⟨hx, ((((gr x r).mp xr).2.2 i j).mp ij).2⟩

/-- A tail-complementing colour cannot be universally Baire. -/
theorem TailColor.not_ub (CM : M.Models ZFC)
    (reals : Baire_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) w R)
    (hd : M.mem d w) (color : TailColor (M := M) w R d A) :
    ¬ UniversalBaire (M := M) w R A := by
  intro ub
  let Z := ZFC.models_zf_l CM
  obtain ⟨e, succ, he⟩ := reals.1.1.2 d hd
  have ne : d ≠ e := fun eq =>
    KP.mem_irrefl_d (ZF.modelsKP Z) e (eq ▸ succ.predecessor_mem)
  obtain ⟨X, T, space⟩ := space_exists Z reals.1
  obtain ⟨f, cont, bits⟩ := char_map Z space reals hd he
  obtain ⟨F, dense, U, hu, law⟩ := ub X T f (topology Z space) cont
  obtain ⟨n, hn, x, y, hx, hy, flip, rx, ry, same⟩ := same_open CM space dense hu
  obtain ⟨r, hr, xr⟩ := cont.1.2.1 x hx
  obtain ⟨s, hs, ys⟩ := cont.1.2.1 y hy
  have diff := color r hr s hs n hn (by
    intro i hi ni
    rw [(bits y s ys).digit ne hi, (bits x r xr).digit ne hi, flip i hi]
    simp [ni])
  have agree {t v} (ht : M.mem t X) (hv : M.mem v R) (tv : Rd_entry_d t v f)
      (rt : ResidualPoint (M := M) w T F t) : M.mem t U ↔ M.mem v A := by
    refine (law t ht rt).trans ⟨?_, fun h => ⟨v, hv, tv, h⟩⟩
    rintro ⟨s', hs', ts, good⟩
    exact cont.1.2.2 t ht s' hs' v hv ts tv ▸ good
  have clash := (agree hx hr xr rx).symm.trans (same.trans (agree hy hs ys ry))
  exact iff_not_self (clash.symm.trans diff)

end UltimateL.Intro.Category
