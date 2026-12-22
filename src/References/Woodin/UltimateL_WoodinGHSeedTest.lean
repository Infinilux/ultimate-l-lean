import UltimateL_WoodinGHSelectedLimit
import YesMetaZFC.SetTheory.InnerModel.Relative.RealSeed

/-! A seed test on a weak transitive carrier. A native transitive closure
might be too large, so the formula checks an explicit finite membership
bound and never appeals to separation in the carrier. -/
namespace UltimateL.Intro.Remark44.Bounded
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_predicate GhReach_d / ghReach_m (x R) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(x,R) ∨ ∃ r ∈ R,
    Formula.satisfies_extensionalEq_iff_eq(x,r) ∨ ∃ p ∈ r,
    Formula.satisfies_extensionalEq_iff_eq(x,p) ∨ ∃ q ∈ p,
    Formula.satisfies_extensionalEq_iff_eq(x,q) ∨ ∃ n ∈ q,
    Formula.satisfies_extensionalEq_iff_eq(x,n)⟫

set_predicate GhSomeSeed_d / ghSomeSeed_m (d) in M :=
  ⟪Formula.satisfies_extensionalEq_iff_eq(d,d) ∧
    ∃ S w R A p, Formula.satisfies_isOrdinal_iff(w) ∧ Formula.satisfies_isOmega_iff(w) ∧
    (∀ r, r ∈ R ↔ Fn0_d(w,w,r)) ∧ A ⊆ R ∧ pair_sat_l(p,A,R) ∧
    Formula.satisfies_isTransitive_iff(S) ∧ p ∈ S ∧
    (∀ x ∈ S, Formula.satisfies_extensionalEq_iff_eq(x,p) ∨
      Formula.satisfies_extensionalEq_iff_eq(x,A) ∨ GhReach_d(x,R)) ∧ GhReady_d(S)⟫

private theorem reach_native {Y : M.Domain} (tr : M.TransitiveSet Y)
    (ne : Nonempty {a // M.mem a Y}) (n : Nat)
    (x R : (rt_model_l Y ne).Domain) :
    tc_real_reach_d (rt_model_l Y ne) n x R ↔ tc_real_reach_d M n x.val R.val := by
  induction n generalizing R with
  | zero => exact ⟨congrArg Subtype.val,Subtype.ext⟩
  | succ n ih =>
    refine or_congr ⟨congrArg Subtype.val,Subtype.ext⟩ ⟨?_,?_⟩
    · rintro ⟨a,ha,h⟩
      exact ⟨a.val,ha,(ih a).mp h⟩
    · rintro ⟨a,ha,h⟩
      let b : (rt_model_l Y ne).Domain := ⟨a,tr R.val R.property a ha⟩
      exact ⟨b,ha,(ih b).mpr h⟩

include Z

private theorem gh_seed_bound {w R A S p : M.Domain}
    (real : Baire_d I w R) (sub : M.MemberSubset A R)
    (pair : Pair_d M p A R) (tc : Tc_d (M := M) p S) :
    ∀ x, M.mem x S → x = p ∨ x = A ∨ tc_real_reach_d M 4 x R := by
  obtain ⟨D,tD⟩ := ZF.tc_exists_l I Z R
  obtainₛ U,hu := ⟪D ∪ {A}⟫
  obtainₛ V,hv := ⟪U ∪ {p}⟫
  have read a : M.mem a V ↔ (M.mem a D ∨ a = A) ∨ a = p :=
    (hv a).trans (or_congr (hu a) Iff.rfl)
  have tr : M.TransitiveSet V := by
    intro a ha b hb
    apply (read b).mpr
    rcases (read a).mp ha with (ad|rfl)|rfl
    · exact .inl (.inl (tD.1 a ad b hb))
    · exact .inl (.inl (tD.1 R tD.2.1 b (sub b hb)))
    · rcases (pair b).mp hb with rfl|rfl
      · exact .inl (.inr rfl)
      · exact .inl (.inl tD.2.1)
  intro x hx
  rcases (read x).mp (tc.2.2 V tr ((read p).mpr (.inr rfl)) x hx) with (xd|xa)|xp
  · exact .inr (.inr ((tc_real_reach_l Z real.1
      (fun r hr => fn0_of_function_l (ZF.modelsKP Z) ((real.2 r).mp hr)) tD x).mp xd))
  · exact .inr (.inl xa)
  · exact .inl xp

set_option maxHeartbeats 800000 in
/-- A transitive carrier containing every real recognizes exactly the
actual seeds of subsets of that space. The free dummy can be any row. -/
theorem gh_some_seed_iff {w R Y : M.Domain} (real : Baire_d I w R)
    (tr : M.TransitiveSet Y) (all : M.MemberSubset R Y)
    (ne : Nonempty {a // M.mem a Y}) (d : (rt_model_l Y ne).Domain) :
    GhSomeSeed_d d ↔ ∃ A S, M.MemberSubset A R ∧ Seed (M := M) A R S ∧
      ∃ sy : M.mem S Y, GhReadyAt (M := M) S Y sy := by
  let N := rt_model_l Y ne
  let k := ZF.modelsKP Z
  have full (a : N.Domain) (y : M.Domain) : M.mem y a.val ↔ ∃ b, N.mem b a ∧ b.val = y :=
    ⟨fun h => ⟨⟨y,tr a.val a.property y h⟩,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  have read (u : N.Domain) (eq : u.val = w) (x : N.Domain) :
      Fn0_d u u x ↔ M.mem x.val R := by
    rw [rt_fn_l tr ne Z.1, eq,real.2]
    exact ⟨fn0_function_l k,fn0_of_function_l k⟩
  constructor
  · rintro ⟨_,S,u,r,A,p,ord,om,reals,sub,pair,tS,ps,bound,ready⟩
    have eq := rt_omega_eq_l tr ne k real.1 u ord om
    have rr : r.val = R := Z.1.eq_of_same_members _ _ fun x => by
      constructor
      · intro h
        let a : N.Domain := ⟨x,tr r.val r.property x h⟩
        exact (read u eq a).mp ((reals a).mp h)
      · intro h
        let a : N.Domain := ⟨x,all x h⟩
        exact (reals a).mpr ((read u eq a).mpr h)
    have ap : M.MemberSubset A.val R := fun x hx => rr ▸
      (show M.mem x r.val from sub ⟨x,tr A.val A.property x hx⟩ hx)
    have pp : Pair_d M p.val A.val R := rr ▸ image_pair_l Subtype.val full pair
    refine ⟨A.val,S.val,ap,⟨p.val,pp,image_transitive_l Subtype.val full tS,ps,?_⟩,
      S.property,ready⟩
    intro U tu pu x xs
    let a : N.Domain := ⟨x,tr S.val S.property x xs⟩
    rcases bound a xs with h|h|h
    · exact (show p.val = x from (congrArg Subtype.val h).symm) ▸ pu
    · exact (show A.val = x from (congrArg Subtype.val h).symm) ▸ tu p.val pu A.val ((pp A.val).mpr (.inl rfl))
    · have hit : tc_real_reach_d M 4 x R := rr ▸ (reach_native tr ne 4 a r).mp h
      exact tc_real_reach_mem_l tu (tu p.val pu R ((pp R).mpr (.inr rfl))) 4 hit
  · rintro ⟨A,S,sub,⟨p,pair,tc⟩,sy,ready⟩
    have py := tr S sy p tc.2.1
    have ry := tr p py R ((pair R).mpr (.inr rfl))
    have ay := tr p py A ((pair A).mpr (.inl rfl))
    obtain ⟨_,lim,lev,_⟩ := gh_ready_limit Z tr sy ready
    obtain ⟨_,_,wy,_⟩ := gh_rud_closed_real_core Z real (plain_jensen_limit_rud Z lim lev) ry
    let u : N.Domain := ⟨w,wy⟩
    let r : N.Domain := ⟨R,ry⟩
    refine ⟨rfl,⟨S,sy⟩,u,r,⟨A,ay⟩,⟨p,py⟩,rt_ordinal_l tr ne u (real.1.isOrdinal k),
      rt_omega_l tr ne Z.1 u real.1,fun x => (read u rfl x).symm,fun x => sub x.val,
      ?_,fun a ha b hb => tc.1 a.val ha b.val hb,tc.2.1,?_,ready⟩
    · intro a
      exact (pair a.val).trans (or_congr ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩
        ⟨fun eq => Subtype.ext eq,fun eq => congrArg Subtype.val eq⟩)
    · intro a ha
      rcases gh_seed_bound Z real sub pair tc a.val ha with h|h|h
      · exact .inl (Subtype.ext h)
      · exact .inr (.inl (Subtype.ext h))
      · exact .inr (.inr ((reach_native tr ne 4 a r).mpr h))

#print axioms gh_some_seed_iff
end UltimateL.Intro.Remark44.Bounded
