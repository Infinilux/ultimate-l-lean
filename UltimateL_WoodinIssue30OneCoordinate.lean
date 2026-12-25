import UltimateL_WoodinIssue30CoordinatePoint
/-!
# Recovering an entire coordinate from conflicts between singletons
-/
namespace UltimateL.Intro.WeakCollapse.Steel66.Symmetric
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k

variable {w δ K P R F i j x y p q a b d c κ A B S : M.Domain}


variable (L : Levy Z w δ K P R) (hw : M.IsOmega w)
include Z L hw

theorem make_point (od : M.IsOrdinal δ) {n : M.Domain}
    (ad : M.mem a δ) (nw : M.mem n w) (pos : KPair_d M i a n) (xa : M.mem x a) :
    ∃ p, M.mem p P ∧ Point (M:=M) i x p := by
  obtain ⟨o,empty⟩ := KP.exists_empty k
  have e : Fn_d I w K δ o := ZF.fn_empty_l I Z hw empty
  obtain ⟨p,d,pair,ins,pf,_⟩ := ZF.pfn_insert_l I Z e.1
    ((L.positions i).mpr ⟨a,ad,n,nw,pos⟩) (od.transitive _ ad _ xa)
    (fun ⟨_,_,_,h⟩ => empty _ h)
  have one : Point (M:=M) i x p := by
    intro t
    apply (ins t).trans
    exact ⟨fun h => h.elim (fun u => (empty t u).elim) (fun eq => eq.symm ▸ pair),
      fun p' => Or.inr (kpair_unique_l M Z.1 p' pair)⟩
  refine ⟨p,(L.conditions p).mpr ⟨⟨pf,ZF.finite_insert_l I Z hw e.2 ins⟩,?_⟩,one⟩
  intro j y t
  obtain ⟨rfl,rfl⟩ := one.read Z t
  exact ⟨a,ad,n,nw,pos,xa⟩

theorem merge_points (hp : M.mem p P) (hq : M.mem q P)
    (one : Point (M:=M) i x p) (two : Point (M:=M) j y q) (diff : i ≠ j) :
    ∃ r, M.mem r P ∧ Entry_d M r p R ∧ Entry_d M r q R := by
  obtain ⟨s,fs,ps,qs⟩ := ZF.fn_union_l I Z hw ((L.conditions p).mp hp).1
    ((L.conditions q).mp hq).1 (one.common Z two diff)
  obtainₛ r,h := ⟪p ∪ q⟫
  have sub : M.MemberSubset r s := fun t ht => ((h t).mp ht).elim (ps t) (qs t)
  have hr : M.mem r P := by
    refine (L.conditions r).mpr ⟨⟨pfn_subset_l I fs.1 sub,ZF.finite_subset_l I Z fs.2 sub⟩,?_⟩
    rintro u v ⟨t,uv,ht⟩
    rcases (h t).mp ht with h' | h'
    · exact ((L.conditions p).mp hp).2 u v ⟨t,uv,h'⟩
    · exact ((L.conditions q).mp hq).2 u v ⟨t,uv,h'⟩
  exact ⟨r,hr,(L.order _ _).mpr ⟨hr,hp,fun t h' => (h t).mpr (Or.inl h')⟩,
    (L.order _ _).mpr ⟨hr,hq,fun t h' => (h t).mpr (Or.inr h')⟩⟩

theorem same_coordinate (auto : Aut_d M P R P F)
    (pq : Entry_d M p q F) (ab : Entry_d M a b F)
    {x' y' j' : M.Domain} (px : Point (M:=M) i x p) (ax : Point (M:=M) i x' a)
    (qy : Point (M:=M) j y q) (by' : Point (M:=M) j' y' b) : j = j' := by
  apply Classical.byContradiction
  intro neq
  obtain ⟨t,ht,tq,tb⟩ := merge_points Z L hw (auto.domain _ _ pq).2
    (auto.domain _ _ ab).2 qy by' neq
  obtain ⟨r,rt⟩ := auto.onto _ ht
  have psub := ((L.order r p).mp ((auto.order _ _ _ _ rt pq).mpr tq)).2.2
  have asub := ((L.order r a).mp ((auto.order _ _ _ _ rt ab).mpr tb)).2.2
  obtain ⟨u,iux,hp⟩ := px.entry Z
  obtain ⟨v,ivx,ha⟩ := ax.entry Z
  have eq := ((L.conditions r).mp (auto.domain _ _ rt).1).1.1.1.2 i x x'
    ⟨u,iux,psub _ hp⟩ ⟨v,ivx,asub _ ha⟩
  subst x'
  obtain rfl := px.unique Z ax
  obtain rfl := auto.functional _ _ _ pq ab
  exact neq (qy.read Z (by'.entry Z)).1

#print axioms same_coordinate
end UltimateL.Intro.WeakCollapse.Steel66.Symmetric
